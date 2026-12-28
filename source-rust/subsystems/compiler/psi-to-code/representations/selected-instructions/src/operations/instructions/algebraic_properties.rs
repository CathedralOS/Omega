#![deny(clippy::wildcard_enum_match_arm)]
#![deny(unreachable_patterns)]

//! Exact value laws of selected operations. All laws apply to the selected
//! operand order and width, including encoded immediates. They describe the
//! value only. Rewrites must preserve provenance, implicit inputs (including
//! floating control), live flags, and tied or clobbered registers.

use super::{
    Bmi2ShiftDirection, IeeeFloatArithmeticOperation, IeeeFloatFormat, IeeeFloatToIntegerDomain,
    IntegerBinary512, IntegerUnary512, MemoryEffect, PackedDifferenceOp, RematerializationClass,
    SelectedInstructionKind, ShiftedAluOp, SseIntegerOp, SseUnaryOp, VectorWidthBits, VnniEncoding,
};
use crate::{SaturatingCarrier, TrappingForm, TrappingOperation};
use target::{Aarch64TargetFeature, X86TargetFeature};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ZeroIdentity {
    None,
    BothOperands,
    RightOnly,
}

/// Width of the operation, which may differ from the result of a reduction,
/// conversion or lane transfer. Vector widths follow `vector_metadata`
/// (widest register, per register for pairs). Bits64 uses the 64-bit carrier.
/// Narrow scalar transfers use the smallest available scalar width.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OperandValueWidth {
    None,
    Scalar64,
    Scalar32,
    Float64,
    Float32,
    Vec128,
    Vec256,
    Vec512,
}

/// Necessary range proof at a speculative execution site. Always retain the
/// original accepted fact and check the actual operand and result types.
/// A selected I64 operation can carry a narrower or unsigned source value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObligationSafety {
    AlwaysTotal,
    /// The count must be nonnegative and strictly below the carrier width.
    /// Also check `AlgebraicProperties::requires_shift_result_proof`.
    ShiftCountBelowWidth {
        width_bits: u8,
    },
    /// Prove representability in the selected arithmetic domain and the
    /// original type. For signed division *and remainder*, prove a defined
    /// quotient (nonzero divisor and no MIN / -1).
    ExactIntArithmetic {
        signed: bool,
    },
    /// Only for forms where a nonzero divisor suffices.
    DivisionByNonZero,
    /// No integer range proof alone permits speculation.
    MemoryOrBarrier,
}

/// Relative cost for a rematerialization candidate. Admission still checks
/// available inputs, target encoding, and immutable storage for memory reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RematTier {
    Never,
    ZeroCostConstant,
    CheapSingleAlu,
    CheapAddress,
    ReadOnlyMemory,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AlgebraicProperties {
    /// A deterministic register value at its admitted site. Speculation
    /// additionally requires satisfying `obligation_safety` at the new site.
    pub is_pure_value_op: bool,
    pub commutative: bool,
    pub associative: bool,
    pub idempotent: bool,
    pub self_inverse_to_zero: bool,
    pub zero_identity: ZeroIdentity,
    /// A zero right operand gives zero. Only commutativity implies the reverse.
    pub zero_absorbing: bool,
    pub value_width: OperandValueWidth,
    pub obligation_safety: ObligationSafety,
    /// Exact and trapping left shifts additionally require the mathematical
    /// result to fit the original carrier, even with a legal shift count.
    pub requires_shift_result_proof: bool,
    pub remat_tier: RematTier,
    /// A necessary feature known from this form. A target alternative or
    /// register assignment may impose more requirements (e.g. EVEX.VL).
    /// None gives no feature information and does not establish support.
    pub required_x86_feature: Option<X86TargetFeature>,
    /// Same convention as `required_x86_feature`.
    pub required_aarch64_feature: Option<Aarch64TargetFeature>,
}

const _: () = assert!(size_of::<AlgebraicProperties>() <= 16);

use Aarch64TargetFeature as Arm;
use ObligationSafety::{
    AlwaysTotal, DivisionByNonZero, ExactIntArithmetic, MemoryOrBarrier, ShiftCountBelowWidth,
};
use OperandValueWidth::{Float32, Float64, Scalar32, Scalar64};
use X86TargetFeature as X86;

// Reusable laws, independent of carrier width and encoding. Integer operations
// with checked intermediates must never inherit wrapping associativity.
const VALUE: AlgebraicProperties = AlgebraicProperties {
    is_pure_value_op: true,
    commutative: false,
    associative: false,
    idempotent: false,
    self_inverse_to_zero: false,
    zero_identity: ZeroIdentity::None,
    zero_absorbing: false,
    value_width: OperandValueWidth::None,
    obligation_safety: AlwaysTotal,
    requires_shift_result_proof: false,
    remat_tier: RematTier::Never,
    required_x86_feature: None,
    required_aarch64_feature: None,
};
const BLOCKED: AlgebraicProperties = AlgebraicProperties {
    is_pure_value_op: false,
    obligation_safety: MemoryOrBarrier,
    ..VALUE
};
const COMMUTATIVE: AlgebraicProperties = AlgebraicProperties {
    commutative: true,
    ..VALUE
};
const ADD: AlgebraicProperties = AlgebraicProperties {
    zero_identity: ZeroIdentity::BothOperands,
    associative: true,
    ..COMMUTATIVE
};
const BOUNDED_ADD: AlgebraicProperties = AlgebraicProperties {
    associative: false,
    ..ADD
};
const SHIFT: AlgebraicProperties = AlgebraicProperties {
    zero_identity: ZeroIdentity::RightOnly,
    ..VALUE
};
const SUBTRACT: AlgebraicProperties = AlgebraicProperties {
    self_inverse_to_zero: true,
    ..SHIFT
};
const PRODUCT: AlgebraicProperties = AlgebraicProperties {
    zero_absorbing: true,
    ..COMMUTATIVE
};
const MULTIPLY: AlgebraicProperties = AlgebraicProperties {
    associative: true,
    ..PRODUCT
};
const AVERAGE: AlgebraicProperties = AlgebraicProperties {
    idempotent: true,
    ..COMMUTATIVE
};
const MIN_MAX: AlgebraicProperties = AlgebraicProperties {
    associative: true,
    ..AVERAGE
};
const AND: AlgebraicProperties = AlgebraicProperties {
    zero_absorbing: true,
    ..MIN_MAX
};
const OR: AlgebraicProperties = AlgebraicProperties {
    idempotent: true,
    ..ADD
};
const XOR: AlgebraicProperties = AlgebraicProperties {
    self_inverse_to_zero: true,
    ..ADD
};
const SELF_ZERO: AlgebraicProperties = AlgebraicProperties {
    self_inverse_to_zero: true,
    ..VALUE
};
const DIFFERENCE: AlgebraicProperties = AlgebraicProperties {
    commutative: true,
    ..SELF_ZERO
};
// ANDNOT(left, right) computes !left & right.
const AND_NOT: AlgebraicProperties = AlgebraicProperties {
    zero_absorbing: true,
    ..SELF_ZERO
};
const RIGHT_ZERO: AlgebraicProperties = AlgebraicProperties {
    zero_absorbing: true,
    ..VALUE
};

impl AlgebraicProperties {
    const fn width(self, value_width: OperandValueWidth) -> Self {
        Self {
            value_width,
            ..self
        }
    }

    const fn guarded(self, obligation_safety: ObligationSafety) -> Self {
        Self {
            obligation_safety,
            ..self
        }
    }

    const fn checked_shift(self, width_bits: u8, left: bool) -> Self {
        Self {
            obligation_safety: ShiftCountBelowWidth { width_bits },
            requires_shift_result_proof: left,
            ..self
        }
    }

    const fn cheap(self) -> Self {
        Self {
            remat_tier: RematTier::CheapSingleAlu,
            ..self
        }
    }

    const fn address(self) -> Self {
        Self {
            remat_tier: RematTier::CheapAddress,
            ..self
        }
    }

    const fn x86(self, feature: X86TargetFeature) -> Self {
        Self {
            required_x86_feature: Some(feature),
            ..self
        }
    }

    const fn arm(self, feature: Aarch64TargetFeature) -> Self {
        Self {
            required_aarch64_feature: Some(feature),
            ..self
        }
    }
}

const fn float_width(format: IeeeFloatFormat) -> OperandValueWidth {
    match format {
        IeeeFloatFormat::Binary32 => Float32,
        IeeeFloatFormat::Binary64 => Float64,
    }
}

const fn scalar_width(bytes: u8) -> OperandValueWidth {
    if bytes <= 4 { Scalar32 } else { Scalar64 }
}

const EXACT_WORD: ObligationSafety = ExactIntArithmetic { signed: true };

const fn carrier_width(carrier: SaturatingCarrier) -> OperandValueWidth {
    scalar_width((carrier.bits() / 8) as u8)
}

const fn trapping(form: TrappingForm) -> AlgebraicProperties {
    let signed = form.carrier.is_signed();
    let width_bits = form.carrier.bits() as u8;
    let properties = BLOCKED.width(carrier_width(form.carrier));
    match form.operation {
        TrappingOperation::ShiftLeft => properties.checked_shift(width_bits, true),
        TrappingOperation::ShiftRight => properties.checked_shift(width_bits, false),
        TrappingOperation::Divide | TrappingOperation::Remainder if !signed => {
            properties.guarded(DivisionByNonZero)
        }
        TrappingOperation::Add
        | TrappingOperation::Subtract
        | TrappingOperation::Multiply
        | TrappingOperation::Convert { .. }
        | TrappingOperation::Divide
        | TrappingOperation::Remainder => properties.guarded(ExactIntArithmetic { signed }),
    }
}

const fn shifted_alu(operation: ShiftedAluOp, shift: u8) -> AlgebraicProperties {
    // A shifted RHS breaks symmetry. A zero RHS still shifts to zero.
    match operation {
        ShiftedAluOp::Add if shift == 0 => ADD,
        ShiftedAluOp::Subtract if shift == 0 => SUBTRACT,
        ShiftedAluOp::BitwiseAnd if shift == 0 => AND,
        ShiftedAluOp::BitwiseOr if shift == 0 => OR,
        ShiftedAluOp::BitwiseXor if shift == 0 => XOR,
        ShiftedAluOp::Add
        | ShiftedAluOp::Subtract
        | ShiftedAluOp::BitwiseOr
        | ShiftedAluOp::BitwiseXor => SHIFT,
        ShiftedAluOp::BitwiseAnd => RIGHT_ZERO,
    }
}

const fn vnni_feature(encoding: VnniEncoding) -> X86TargetFeature {
    match encoding {
        VnniEncoding::Vex => X86::AvxVnni,
        VnniEncoding::Evex => X86::Avx512Vnni,
    }
}

const fn sse_binary(operation: SseIntegerOp) -> AlgebraicProperties {
    use SseIntegerOp::*;
    match operation {
        AddBytes | AddWords | AddDoublewords | AddBytesUnsignedSaturating => {
            ADD.cheap().x86(X86::Sse2)
        }
        AddWordsSignedSaturating => BOUNDED_ADD.cheap().x86(X86::Sse2),
        SubBytes
        | SubWords
        | SubDoublewords
        | SubBytesUnsignedSaturating
        | SubWordsSignedSaturating => SUBTRACT.cheap().x86(X86::Sse2),
        MulLowWords => MULTIPLY.x86(X86::Sse2),
        MulLowDoublewords => MULTIPLY.x86(X86::Sse4_1),
        And | MinBytesUnsigned => AND.cheap().x86(X86::Sse2),
        Or | MaxBytesUnsigned => OR.cheap().x86(X86::Sse2),
        Xor => XOR.cheap().x86(X86::Sse2),
        AddFloat32 | SubFloat32 | MulFloat32 => VALUE,
        SadUnsignedBytes => DIFFERENCE.x86(X86::Sse2),
        UnpackLowQuadwords => VALUE.x86(X86::Sse2),
        MinWordsSigned | MaxWordsSigned => MIN_MAX.cheap().x86(X86::Sse2),
        MinWordsUnsigned | MinDoublewordsUnsigned => AND.cheap().x86(X86::Sse4_1),
        MaxWordsUnsigned | MaxDoublewordsUnsigned => OR.cheap().x86(X86::Sse4_1),
        MinDoublewordsSigned | MaxDoublewordsSigned => MIN_MAX.cheap().x86(X86::Sse4_1),
    }
}

const fn sse_unary(operation: SseUnaryOp) -> AlgebraicProperties {
    use SseUnaryOp::*;
    match operation {
        SplatFloat32 => VALUE,
        AbsWords | AbsDoublewords => VALUE.x86(X86::Ssse3),
        SignExtendWordsToDoublewords | ZeroExtendBytesToWords | ZeroExtendBytesToDoublewords => {
            VALUE.x86(X86::Sse4_1)
        }
    }
}

const fn binary_512(operation: IntegerBinary512) -> AlgebraicProperties {
    use IntegerBinary512::*;
    use X86::{Avx512bw, Avx512dq, Avx512f};
    match operation {
        AddByte | AddWord | AddUnsignedByteSaturating | AddUnsignedWordSaturating => {
            ADD.cheap().x86(Avx512bw)
        }
        AddSignedByteSaturating | AddSignedWordSaturating => BOUNDED_ADD.cheap().x86(Avx512bw),
        AddDword | AddQword => ADD.cheap().x86(Avx512f),
        SubByte
        | SubWord
        | SubUnsignedWordSaturating
        | SubSignedByteSaturating
        | SubUnsignedByteSaturating
        | SubSignedWordSaturating => SUBTRACT.cheap().x86(Avx512bw),
        SubDword | SubQword => SUBTRACT.cheap().x86(Avx512f),
        MinUnsignedWord | MinUnsignedByte => AND.cheap().x86(Avx512bw),
        MaxUnsignedWord | MaxUnsignedByte => OR.cheap().x86(Avx512bw),
        MinSignedByte | MaxSignedByte | MinSignedWord | MaxSignedWord => {
            MIN_MAX.cheap().x86(Avx512bw)
        }
        MinSignedDword | MaxSignedDword => MIN_MAX.cheap().x86(Avx512f),
        AverageUnsignedByte => AVERAGE.cheap().x86(Avx512bw),
        MulLowWord => MULTIPLY.x86(Avx512bw),
        MulLowDword => MULTIPLY.x86(Avx512f),
        MulHighRoundScaleWord | MulAddWords => PRODUCT.x86(Avx512bw),
        MulAddBytesSaturating => RIGHT_ZERO.x86(Avx512bw),
        PackUnsignedBytes | PackSignedWords => VALUE.x86(Avx512bw),
        And => AND.cheap().x86(Avx512f),
        AndNot => AND_NOT.cheap().x86(Avx512f),
        Or => OR.cheap().x86(Avx512f),
        Xor => XOR.cheap().x86(Avx512f),
        CmpEqByte | CmpEqWord => COMMUTATIVE.x86(Avx512bw),
        CmpGtSignedByte | CmpGtSignedWord => SELF_ZERO.x86(Avx512bw),
        CmpEqDword | CmpEqQword => COMMUTATIVE.x86(Avx512dq),
        CmpGtSignedDword | CmpGtSignedQword => SELF_ZERO.x86(Avx512dq),
    }
}

const fn unary_512(operation: IntegerUnary512) -> AlgebraicProperties {
    use IntegerUnary512::*;
    match operation {
        AbsByte | AbsWord => VALUE.x86(X86::Avx512bw),
        AbsDword => VALUE.x86(X86::Avx512f),
        LeftWord(..) | RightWord(..) | RightArithmeticWord(..) => SHIFT.cheap().x86(X86::Avx512bw),
        LeftDword(..) | RightDword(..) | RightArithmeticDword(..) => {
            SHIFT.cheap().x86(X86::Avx512f)
        }
    }
}

const fn lane_feature_512(lane_bytes: u8) -> X86TargetFeature {
    if lane_bytes < 4 {
        X86::Avx512bw
    } else {
        X86::Avx512f
    }
}

impl SelectedInstructionKind {
    /// Exact laws and speculation requirements for every selected form.
    /// Memory-backed arithmetic never inherits the laws of its register twin.
    pub const fn algebraic_properties(&self) -> AlgebraicProperties {
        use X86::{Avx, Avx2, Avx512f};
        let mut properties = match *self {
            // Register computations, with no incoming condition-code dependency.
            Self::WrappingAddI64 => ADD.width(Scalar64).cheap(),
            Self::WrappingSubtractI64 => SUBTRACT.width(Scalar64).cheap(),
            Self::WrappingMultiplyI64 => MULTIPLY.width(Scalar64),
            Self::MultiplyHighI64 | Self::MultiplyHighU64 => PRODUCT.width(Scalar64),
            Self::BitwiseAndI64 => AND.width(Scalar64).cheap(),
            Self::BitwiseOrI64 => OR.width(Scalar64).cheap(),
            Self::BitwiseXorI64 => XOR.width(Scalar64).cheap(),
            Self::Bmi1AndnI64 => AND_NOT.width(Scalar64).cheap().x86(X86::Bmi1),
            Self::Bmi1BlsrI64 | Self::Bmi1TrailingZerosU64 => {
                VALUE.width(Scalar64).cheap().x86(X86::Bmi1)
            }
            Self::LzcntU64 => VALUE.width(Scalar64).cheap().x86(X86::Lzcnt),
            Self::LzcntU32 => VALUE.width(Scalar32).cheap().x86(X86::Lzcnt),
            Self::LeadingZerosNonZeroU64 => VALUE.width(Scalar64),
            Self::LeadingZerosNonZeroU32 => VALUE.width(Scalar32),
            Self::TrailingZerosNonZeroU64 => VALUE.width(Scalar64).cheap(),
            Self::TrailingZerosNonZeroU32 => VALUE.width(Scalar32).cheap(),
            Self::Bmi1TrailingZerosU32 => VALUE.width(Scalar32).cheap().x86(X86::Bmi1),
            Self::Bmi2BzhiU64 => RIGHT_ZERO.width(Scalar64).cheap().x86(X86::Bmi2),
            Self::Sse42CountOnesU64 => VALUE.width(Scalar64).x86(X86::Popcnt),
            Self::Sse42CountOnesU32 => VALUE.width(Scalar32).x86(X86::Popcnt),
            Self::WrappingShiftLeftI64
            | Self::WrappingShiftRightI64
            | Self::WrappingShiftRightU64
            | Self::ShiftLeftI64Immediate { .. }
            | Self::ShiftRightI64Immediate { .. }
            | Self::ShiftRightU64Immediate { .. }
            | Self::RotateRightI64Immediate { .. } => SHIFT.width(Scalar64).cheap(),
            Self::RotateRightI32Immediate { .. } => SHIFT.width(Scalar32).cheap(),
            Self::Bmi2WrappingShiftI64 { .. } => SHIFT.width(Scalar64).cheap().x86(X86::Bmi2),
            Self::ShiftedAluI64 {
                op: operation,
                shift,
                ..
            } => shifted_alu(operation, shift).width(Scalar64).cheap(),
            Self::ShiftedAluI32 {
                op: operation,
                shift,
                ..
            } => shifted_alu(operation, shift).width(Scalar32).cheap(),
            Self::MaterializeI64 { .. }
            | Self::FrameAddress { .. }
            | Self::ImageAddress { .. }
            | Self::MultiplyAddI64
            | Self::CountOnesU64
            | Self::TrailingZerosU64
            | Self::LeadingZerosU64
            | Self::ExtendIntegerWord(..) => VALUE.width(Scalar64),
            Self::CountOnesU32 | Self::TrailingZerosU32 | Self::LeadingZerosU32 => {
                VALUE.width(Scalar32)
            }
            Self::CopyI64
            | Self::BitwiseNotI64
            | Self::SwapBytesU64
            | Self::ZeroExtendU8
            | Self::ZeroExtendU16
            | Self::ZeroExtendU32
            | Self::SignExtendI8
            | Self::SignExtendI16
            | Self::SignExtendI32
            | Self::BitwiseAndI64Mask { .. }
            | Self::ExtractBitsU64 { .. } => VALUE.width(Scalar64).cheap(),
            Self::SwapBytesU32 => VALUE.width(Scalar32).cheap(),
            Self::ByteViewAddress | Self::AddressOffset { .. } | Self::AddShiftedLeftI64 { .. } => {
                SHIFT.width(Scalar64).address()
            }
            // Immediate forms have only one register input. Zero on the right
            // still folds, but the registers cannot be interchanged.
            Self::WrappingAddI64Immediate { .. } => SHIFT.width(Scalar64).address(),
            Self::WrappingSubtractI64Immediate { .. }
            | Self::BitwiseOrI64Immediate { .. }
            | Self::BitwiseXorI64Immediate { .. } => SHIFT.width(Scalar64).cheap(),
            Self::BitwiseAndI64Immediate { .. } => RIGHT_ZERO.width(Scalar64).cheap(),
            Self::WrappingMultiplyI64Immediate { .. } => RIGHT_ZERO.width(Scalar64),
            Self::SaturatingAdd { carrier } => {
                let laws = if carrier.is_signed() {
                    BOUNDED_ADD
                } else {
                    ADD
                };
                laws.width(carrier_width(carrier))
            }
            Self::SaturatingSubtract { carrier } => SUBTRACT.width(carrier_width(carrier)),
            Self::SaturatingMultiply { carrier } => {
                let laws = if carrier.is_signed() {
                    PRODUCT
                } else {
                    MULTIPLY
                };
                laws.width(carrier_width(carrier))
            }

            // Speculation outside the block that established a proof.
            Self::ExactAddI64 { .. } => BOUNDED_ADD.width(Scalar64).guarded(EXACT_WORD),
            Self::ExactSubtractI64 { .. } => SUBTRACT.width(Scalar64).guarded(EXACT_WORD),
            Self::ExactMultiplyI64 { .. } => PRODUCT.width(Scalar64).guarded(EXACT_WORD),
            Self::ExactAddI64Immediate { .. } | Self::ExactSubtractI64Immediate { .. } => {
                SHIFT.width(Scalar64).guarded(EXACT_WORD)
            }
            Self::ExactMultiplyI64Immediate { .. } => {
                RIGHT_ZERO.width(Scalar64).guarded(EXACT_WORD)
            }
            Self::ExactShiftLeftI64 { .. } => SHIFT.width(Scalar64).checked_shift(64, true),
            Self::ExactShiftRightI64 { .. } | Self::ExactShiftRightU64 { .. } => {
                SHIFT.width(Scalar64).checked_shift(64, false)
            }
            Self::Bmi2ExactShiftI64 { direction, .. } => {
                let left = match direction {
                    Bmi2ShiftDirection::Left => true,
                    Bmi2ShiftDirection::RightLogical | Bmi2ShiftDirection::RightArithmetic => false,
                };
                SHIFT.width(Scalar64).checked_shift(64, left).x86(X86::Bmi2)
            }
            Self::TrappingInteger { form } => trapping(form),
            Self::ExactDivideI64 { .. } | Self::ExactRemainderI64 { .. } => {
                BLOCKED.width(Scalar64).guarded(EXACT_WORD)
            }
            Self::ExactDivideU64 { .. }
            | Self::ExactRemainderU64 { .. }
            | Self::WrappingDivideI64 { .. }
            | Self::WrappingRemainderI64 { .. } => {
                BLOCKED.width(Scalar64).guarded(DivisionByNonZero)
            }
            Self::SaturatingDivide { carrier, .. } | Self::SaturatingRemainder { carrier, .. } => {
                BLOCKED
                    .width(carrier_width(carrier))
                    .guarded(DivisionByNonZero)
            }

            // No reassociation, operand exchange or zero folds for IEEE values.
            Self::NearestIeeeFloatArithmetic { form }
            | Self::ScalarFloatBinaryReg { form }
            | Self::ScalarFloatUnaryReg { form }
            | Self::ScalarFloatCompareReg { form } => {
                let properties = VALUE.width(float_width(form.format));
                // Exact truncation needs a finite input and an in-range result.
                // Integer ranges alone cannot discharge that precondition.
                if matches!(
                    form.operation,
                    IeeeFloatArithmeticOperation::TruncateToInteger {
                        domain: IeeeFloatToIntegerDomain::Exact,
                        ..
                    }
                ) {
                    properties.guarded(MemoryOrBarrier)
                } else {
                    properties
                }
            }
            Self::FloatResultPolicy { form } => VALUE.width(float_width(form.format)),
            Self::MaterializeScalarFloatImmediate { format, .. } => {
                VALUE.width(float_width(format))
            }
            Self::CopyFloat64 | Self::BitsToFloat64 => VALUE.width(Float64).cheap(),
            Self::BitsToFloat32 => VALUE.width(Float32).cheap(),
            Self::Float32ToBits => VALUE.width(Scalar32).cheap(),
            Self::Float64ToBits => VALUE.width(Scalar64).cheap(),
            Self::ScalarFloatCompareFlags { format } => BLOCKED.width(float_width(format)),

            // Memory, incoming flags, outgoing flags and control flow.
            Self::Load8 { .. }
            | Self::Load16 { .. }
            | Self::Load32 { .. }
            | Self::Load8Frame { .. }
            | Self::Load16Frame { .. }
            | Self::Load32Frame { .. }
            | Self::Store8Frame { .. }
            | Self::Store16Frame { .. }
            | Self::Store32Frame { .. }
            | Self::Load8Indexed
            | Self::Load16Indexed
            | Self::Load32Indexed
            | Self::CompareShiftedI32 { .. }
            | Self::TestShiftedI32 { .. } => BLOCKED.width(Scalar32),
            Self::LoadPacked { width, .. } | Self::StorePacked { width, .. } => {
                BLOCKED.width(scalar_width(width.byte_size()))
            }
            Self::LoadIndexed { byte_size, .. }
            | Self::StoreIndexed { byte_size, .. }
            | Self::Store { byte_size, .. }
            | Self::CompareMemI64Immediate { byte_size, .. } => {
                BLOCKED.width(scalar_width(byte_size))
            }
            Self::LoadFloat64Frame { .. } | Self::StoreFloat64Frame { .. } => {
                BLOCKED.width(Float64)
            }
            Self::Load64 { .. }
            | Self::Load64Frame { .. }
            | Self::Load64Indexed
            | Self::Store64 { .. }
            | Self::Load64Pair { .. }
            | Self::Store64Pair { .. }
            | Self::AddMemI64 { .. }
            | Self::CompareMemI64 { .. }
            | Self::CompareI64
            | Self::CompareI64Zero
            | Self::CompareI64Immediate { .. }
            | Self::CompareShiftedI64 { .. }
            | Self::TestShiftedI64 { .. }
            | Self::ConditionalCompareI64 { .. }
            | Self::ConditionalCompareI64Immediate { .. }
            | Self::MaterializeBooleanEqual
            | Self::MaterializeBooleanNotEqual
            | Self::MaterializeBooleanI64LessThan
            | Self::MaterializeBooleanI64LessOrEqual
            | Self::MaterializeBooleanU64LessThan
            | Self::MaterializeBooleanU64LessOrEqual
            | Self::SelectI64 { .. }
            | Self::SelectTransformedI64 { .. } => BLOCKED.width(Scalar64),
            Self::VZeroUpper => BLOCKED.x86(Avx),
            Self::AccessorScalarAccess { form, .. } => BLOCKED.width(scalar_width(form.bytes)),
            Self::AtomicAccess { form } => {
                if matches!(form.width, crate::AtomicWidth::Bits128) {
                    BLOCKED.x86(X86::CompareExchange16Bytes)
                } else {
                    BLOCKED.width(scalar_width(form.width.bytes()))
                }
            }
            Self::InvokeNoNormal { .. }
            | Self::TailCall { .. }
            | Self::RegisterAccess { .. }
            | Self::InstalledInterruptCpuCheck { .. }
            | Self::InstalledInterruptTaskCommit { .. }
            | Self::InstalledInterruptTablePublication { .. }
            | Self::PortWrite { .. }
            | Self::AtomicFence
            | Self::Crash
            | Self::PrivilegedCrash
            | Self::CopyBytes
            | Self::VectorCopyBytes
            | Self::StreamingCopy
            | Self::ZeroBytes
            | Self::VectorZeroBytes
            | Self::LoadEncodedScalar
            | Self::StoreEncodedScalar
            | Self::ScanByteSequence { .. }
            | Self::CompareByteSequences
            | Self::HostedExitProcessI32
            | Self::HostedWriteByteI32 { .. }
            | Self::CallUnit { .. }
            | Self::ConditionalBranchNonZero
            | Self::ConditionalBranchZero
            | Self::BranchIfNonZeroI64
            | Self::BranchIfZeroI64
            | Self::ConditionalBranchU64LessThan
            | Self::ConditionalBranchI64LessThan
            | Self::ConditionalBranchU64GreaterOrEqual
            | Self::ConditionalBranchI64GreaterOrEqual
            | Self::ConditionalBranchU64LessOrEqual
            | Self::ConditionalBranchU64GreaterThan
            | Self::Jump
            | Self::ReturnScalar
            | Self::ReturnAggregate { .. }
            | Self::ReturnUnit
            | Self::CallScalar { .. }
            | Self::NormalizedForeignCall { .. }
            | Self::CallAggregate { .. }
            | Self::SaveFloatingControl { .. }
            | Self::RestoreFloatingControl { .. } => BLOCKED,

            // Encoded suboperations have their own exhaustive tables.
            Self::PackedSseBinary128Reg { operation } => sse_binary(operation),
            Self::PackedSseUnary128Reg { operation } => sse_unary(operation),
            Self::PackedIntegerBinary512 { operation } => binary_512(operation),
            Self::PackedIntegerUnary512 { operation } => unary_512(operation),
            Self::PackedBroadcastGpr512 { lane_bytes } => VALUE.x86(lane_feature_512(lane_bytes)),
            Self::PackedLoadInteger512 { lane_bytes }
            | Self::PackedStoreInteger512 { lane_bytes } => {
                BLOCKED.x86(lane_feature_512(lane_bytes))
            }
            Self::PackedSdotAddI8x32ToI32x8Reg {
                vnni_encoding: Some(encoding),
            }
            | Self::PackedAvxVnniDotAddU8I8x32Reg { encoding } => VALUE.x86(vnni_feature(encoding)),
            Self::PackedSdotAddI8x32ToI32x8Reg {
                vnni_encoding: None,
            } => VALUE.x86(Avx2),
            Self::PackedDifferenceReg { op: operation } => {
                use PackedDifferenceOp::*;
                match operation {
                    AbsDiffU8x16 | AbsDiffU16x8 | AbsDiffI32x4 | AbsDiffU32x4 => {
                        DIFFERENCE.arm(Arm::Neon)
                    }
                    AccumulatePairsU8x16 | AccumulatePairsU16x8 | AccumulatePairsI16x8 => {
                        VALUE.arm(Arm::Neon)
                    }
                }
            }

            // Register forms. Unsigned min and max share the laws of AND and OR
            // respectively. Only unsigned saturating addition is associative.
            Self::PackedAddI16x8Reg
            | Self::PackedAddU32x4Reg
            | Self::PackedAddU64x2Reg
            | Self::PackedAddU8x16Reg
            | Self::PackedSaturatingAddU16x8Reg
            | Self::PackedSaturatingAddU8x16Reg => ADD.cheap().x86(Avx).arm(Arm::Neon),
            Self::PackedAddI16x16Reg
            | Self::PackedAddI32x8Reg
            | Self::PackedAddI64x4Reg
            | Self::PackedAddU8x32Reg
            | Self::PackedSaturatingAddU16x16Reg
            | Self::PackedSaturatingAddU8x32Reg => ADD.cheap().x86(Avx2),
            Self::PackedBitAndNotI16x8Reg | Self::PackedBitAndNotU32x4Reg => {
                AND_NOT.cheap().x86(Avx).arm(Arm::Neon)
            }
            Self::PackedAndNotU8x32Reg => AND_NOT.cheap().x86(Avx2),
            Self::PackedBitAndI16x8Reg
            | Self::PackedBitAndU32x4Reg
            | Self::PackedBitAndU8x16Reg
            | Self::PackedMinU16x8Reg
            | Self::PackedMinU32x4Reg
            | Self::PackedMinU8x16Reg => AND.cheap().x86(Avx).arm(Arm::Neon),
            Self::PackedAndU8x32Reg
            | Self::PackedMinU16x16Reg
            | Self::PackedMinU32x8Reg
            | Self::PackedMinU8x32Reg => AND.cheap().x86(Avx2),
            Self::PackedAvgU16x8Reg | Self::PackedAvgU8x16Reg => {
                AVERAGE.cheap().x86(Avx).arm(Arm::Neon)
            }
            Self::PackedSaturatingAddI16x8Reg | Self::PackedSaturatingAddI8x16Reg => {
                BOUNDED_ADD.cheap().x86(Avx).arm(Arm::Neon)
            }
            Self::PackedSaturatingAddI16x16Reg | Self::PackedSaturatingAddI8x32Reg => {
                BOUNDED_ADD.cheap().x86(Avx2)
            }
            Self::PackedCmpEqI16x8Reg
            | Self::PackedCmpEqU32x4Reg
            | Self::PackedCmpEqU64x2Reg
            | Self::PackedCmpEqU8x16Reg => COMMUTATIVE.cheap().x86(Avx).arm(Arm::Neon),
            Self::PackedCmpEqI16x16Reg | Self::PackedCmpEqI64x4Reg | Self::PackedEqualU8x32Reg => {
                COMMUTATIVE.cheap().x86(Avx2)
            }
            Self::PackedWidenAddHighU8x16ToI16x8Reg | Self::PackedWidenAddU8x8ToI16x8Reg => {
                COMMUTATIVE.x86(Avx).arm(Arm::Neon)
            }
            Self::PackedAbsDiffI16x8Reg => DIFFERENCE.x86(Avx).arm(Arm::Neon),
            Self::PackedAbsDiffI16x16Reg | Self::PackedSadU8x32Reg => DIFFERENCE.x86(Avx2),
            Self::PackedMaxI16x8Reg
            | Self::PackedMaxI32x4Reg
            | Self::PackedMaxI8x16Reg
            | Self::PackedMinI16x8Reg
            | Self::PackedMinI32x4Reg
            | Self::PackedMinI8x16Reg => MIN_MAX.cheap().x86(Avx).arm(Arm::Neon),
            Self::PackedMaxI16x16Reg
            | Self::PackedMaxI32x8Reg
            | Self::PackedMaxI8x32Reg
            | Self::PackedMinI16x16Reg
            | Self::PackedMinI32x8Reg
            | Self::PackedMinI8x32Reg => MIN_MAX.cheap().x86(Avx2),
            Self::PackedMulI16x8Reg | Self::PackedMulI32x4Reg => MULTIPLY.x86(Avx).arm(Arm::Neon),
            Self::PackedMulI16x16Reg | Self::PackedMulI32x8Reg => MULTIPLY.x86(Avx2),
            Self::PackedBitOrU32x4Reg
            | Self::PackedBitOrU8x16Reg
            | Self::PackedMaxU16x8Reg
            | Self::PackedMaxU32x4Reg
            | Self::PackedMaxU8x16Reg => OR.cheap().x86(Avx).arm(Arm::Neon),
            Self::PackedMaxU16x16Reg
            | Self::PackedMaxU32x8Reg
            | Self::PackedMaxU8x32Reg
            | Self::PackedOrU8x32Reg => OR.cheap().x86(Avx2),
            Self::PackedWidenMulHighI16x8ToI32x4Reg
            | Self::PackedWidenMulHighI32x4ToI64x2Reg
            | Self::PackedWidenMulHighU32x4ToU64x2Reg
            | Self::PackedWidenMulHighU8x16ToU16x8Reg
            | Self::PackedWidenMulI16x4ToI32x4Reg
            | Self::PackedWidenMulI32x2ToI64x2Reg
            | Self::PackedWidenMulU32x2ToU64x2Reg
            | Self::PackedWidenMulU8x8ToU16x8Reg => PRODUCT.arm(Arm::Neon),
            Self::PackedMulHighRoundScaleI16x8RawReg => PRODUCT.x86(Avx),
            Self::PackedUdotU8x16ToU32x4Reg => PRODUCT.x86(Avx).arm(Arm::DotProd),
            Self::PackedMulAddWordsToI32x4Reg
            | Self::PackedMulHighI16x8Reg
            | Self::PackedMulHighRoundScaleI16x8Reg
            | Self::PackedMulHighU16x8Reg => PRODUCT.x86(Avx).arm(Arm::Neon),
            Self::PackedMaddI16x16ToI32x8Reg
            | Self::PackedMulHighI16x16Reg
            | Self::PackedMulHighRoundScaleI16x16RawReg
            | Self::PackedMulHighRoundScaleI16x16Reg => PRODUCT.x86(Avx2),
            Self::PackedClmulStepU64x2Reg => PRODUCT.x86(X86::Pclmulqdq).arm(Arm::Pmull),
            Self::PackedMulAddBytesU8I8SatToI16x8Reg => RIGHT_ZERO.x86(Avx).arm(Arm::Neon),
            Self::PackedMulAddBytesU8I8SatToI16x16Reg => RIGHT_ZERO.x86(Avx2),
            Self::PackedCmpGtU16x8Reg | Self::PackedSubHalvingU16x8Reg => SELF_ZERO.arm(Arm::Neon),
            Self::PackedCmpGtI16x8Reg
            | Self::PackedCmpGtI32x4Reg
            | Self::PackedCmpGtI64x2Reg
            | Self::PackedCmpGtI8x16Reg => SELF_ZERO.cheap().x86(Avx).arm(Arm::Neon),
            Self::PackedCmpGtI16x16Reg | Self::PackedCmpGtI64x4Reg | Self::PackedCmpGtI8x32Reg => {
                SELF_ZERO.cheap().x86(Avx2)
            }
            Self::PackedShiftLanesI16x8Reg | Self::PackedShiftLanesU16x8Reg => SHIFT.arm(Arm::Neon),
            Self::PackedVexShiftLeftU32x4Reg { .. }
            | Self::PackedVexShiftLeftUniformI16x8Reg
            | Self::PackedVexShiftRightArithmeticI32x4Reg { .. } => SHIFT.cheap().x86(Avx),
            Self::PackedShiftLeftBytesU8x16Reg { .. }
            | Self::PackedShiftLeftI16x8Reg { .. }
            | Self::PackedShiftLeftU64x2Reg { .. }
            | Self::PackedShiftRightArithmeticI16x8Reg { .. }
            | Self::PackedShiftRightBytesU8x16Reg { .. }
            | Self::PackedShiftRightLogicalI16x8Reg { .. }
            | Self::PackedShiftRightLogicalU32x4Reg { .. }
            | Self::PackedShiftRightLogicalU64x2Reg { .. } => SHIFT.cheap().x86(Avx).arm(Arm::Neon),
            Self::PackedSllI16x16Reg { .. }
            | Self::PackedSllI32x8Reg { .. }
            | Self::PackedSraI16x16Reg { .. }
            | Self::PackedSraI32x8Reg { .. }
            | Self::PackedSrlI16x16Reg { .. }
            | Self::PackedSrlI32x8Reg { .. } => SHIFT.cheap().x86(Avx2),
            Self::PackedShiftLeftUniformI16x8Reg => SHIFT.cheap().x86(X86::Sse2),
            Self::PackedShiftLeftU32x4Reg { .. }
            | Self::PackedShiftRightArithmeticI32x4Reg { .. } => {
                SHIFT.x86(X86::Sse2).arm(Arm::Neon)
            }
            Self::PackedSaturatingSubI16x8Reg
            | Self::PackedSaturatingSubI8x16Reg
            | Self::PackedSaturatingSubU16x8Reg
            | Self::PackedSaturatingSubU8x16Reg
            | Self::PackedSubI16x8Reg
            | Self::PackedSubI32x4Reg
            | Self::PackedSubU64x2Reg
            | Self::PackedSubU8x16Reg => SUBTRACT.cheap().x86(Avx).arm(Arm::Neon),
            Self::PackedSaturatingSubI16x16Reg
            | Self::PackedSaturatingSubI8x32Reg
            | Self::PackedSaturatingSubU16x16Reg
            | Self::PackedSaturatingSubU8x32Reg
            | Self::PackedSubI16x16Reg
            | Self::PackedSubI32x8Reg
            | Self::PackedSubI64x4Reg
            | Self::PackedSubU8x32Reg => SUBTRACT.cheap().x86(Avx2),
            Self::PackedBitSelectI16x8Reg
            | Self::PackedCmpGeU16x8Reg
            | Self::PackedHighToGpr64
            | Self::PackedLaneToGpr { .. }
            | Self::PackedWidenHighU8x16ToI16x8Reg
            | Self::PackedMulAddI16x8Reg
            | Self::PackedMulAddI32x4Reg
            | Self::PackedMulSubI16x8Reg
            | Self::PackedMulSubI32x4Reg
            | Self::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg {
                ..
            }
            | Self::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | Self::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
            | Self::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
            | Self::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | Self::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. }
            | Self::PackedWidenMulAddHighI16x8ToI32x4Reg
            | Self::PackedWidenMulAddHighI32x4ToI64x2Reg
            | Self::PackedWidenMulAddHighU32x4ToU64x2Reg
            | Self::PackedWidenMulAddHighU8x16ToU16x8Reg
            | Self::PackedWidenMulAddI16x4ToI32x4Reg
            | Self::PackedWidenMulAddI32x2ToI64x2Reg
            | Self::PackedWidenMulAddU32x2ToU64x2Reg
            | Self::PackedWidenMulAddU8x8ToU16x8Reg => VALUE.arm(Arm::Neon),
            Self::Float64ToVector128 | Self::Vector128ToFloat64 => VALUE.cheap().arm(Arm::Neon),
            Self::PackedCopy256Reg => VALUE.cheap().x86(Avx),
            Self::PackedCopy512Reg => VALUE.cheap().x86(Avx512f),
            Self::PackedCopy128Reg => VALUE.cheap().x86(X86::Sse2).arm(Arm::Neon),
            Self::PackedAddF32x8Reg
            | Self::PackedCmpF32x8Reg { .. }
            | Self::PackedConvertF32x8ToI32x8SaturatingReg
            | Self::PackedConvertI32x8ToF32x8Reg
            | Self::PackedExtractHigh128Of256Reg
            | Self::PackedExtractLow128Of256Reg
            | Self::PackedHsumF32x8ToF32Reg
            | Self::PackedInsertHigh128Of256Reg
            | Self::PackedMaxF32x8Reg
            | Self::PackedMinF32x8Reg
            | Self::PackedMulF32x8Reg
            | Self::PackedSanitizeTblIndicesU8x16Reg
            | Self::PackedSplatF32x8Reg
            | Self::PackedSubF32x8Reg => VALUE.x86(Avx),
            Self::PackedAbsF32x4Reg
            | Self::PackedAbsF64x2Reg
            | Self::PackedAbsI16x8Reg
            | Self::PackedAbsI32x4Reg
            | Self::PackedAbsI8x16Reg
            | Self::PackedAddF32x4Reg
            | Self::PackedAddF64x2Reg
            | Self::PackedAlignRightBytesU8x16Reg { .. }
            | Self::PackedBitSelectF32x4Reg
            | Self::PackedCmpEqF32x4Reg
            | Self::PackedCmpEqF64x2Reg
            | Self::PackedCmpLeF32x4Reg
            | Self::PackedCmpLeF64x2Reg
            | Self::PackedCmpLtF32x4Reg
            | Self::PackedCmpLtF64x2Reg
            | Self::PackedConcatU8x8Reg
            | Self::PackedConvertF32x4ToI32x4SaturatingReg
            | Self::PackedConvertI32x4ToF32x4Reg
            | Self::PackedDivF32x4Reg
            | Self::PackedDivF64x2Reg
            | Self::PackedFromGpr64Pair
            | Self::PackedMaterializeZero
            | Self::PackedMaxF32x4Reg
            | Self::PackedMaxF64x2Reg
            | Self::PackedMinF32x4Reg
            | Self::PackedMinF64x2Reg
            | Self::PackedMovemaskU32x4Reg
            | Self::PackedMovemaskU64x2Reg
            | Self::PackedMovemaskU8x16Reg
            | Self::PackedMulF32x4Reg
            | Self::PackedMulF64x2Reg
            | Self::PackedNarrowI16x8ToU8x8SaturatingReg
            | Self::PackedNarrowI32x4ToI16x4SaturatingReg
            | Self::PackedNarrowI32x4ToI16x4WrappingReg
            | Self::PackedNarrowPairI16x8ToU8x16SaturatingReg
            | Self::PackedNegF32x4Reg
            | Self::PackedNegF64x2Reg
            | Self::PackedPackI32x4PairToI16x8SaturatingReg
            | Self::PackedReduceFloatReg { .. }
            | Self::PackedReduceIntReg { .. }
            | Self::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
            | Self::PackedSdotAddI8x16ToI32x4Reg
            | Self::PackedShuffleGeneralI16x8Reg { .. }
            | Self::PackedShuffleI16x8Reg { .. }
            | Self::PackedShuffleU32x4Reg { .. }
            | Self::PackedSqrtF32x4Reg
            | Self::PackedSqrtF64x2Reg
            | Self::PackedSubF32x4Reg
            | Self::PackedSubF64x2Reg
            | Self::PackedTableLookup2U8x16Reg
            | Self::PackedTblU8x16Reg
            | Self::PackedTblU8x16RawReg
            | Self::PackedToGpr64
            | Self::PackedUdotAddU8x16ToU32x4Reg
            | Self::PackedUnpackHighBytesU8x16Reg
            | Self::PackedUnpackLowBytesU8x16Reg
            | Self::PackedUsdotAddU8I8x16ToI32x4Reg
            | Self::PackedWidenDupU8x4ToI16x8Reg
            | Self::PackedWidenHighI16x8ToI32x4Reg
            | Self::PackedWidenI16x4ToI32x4Reg
            | Self::PackedWidenLowI16x8ToI32x4Reg
            | Self::PackedWidenU8x8ToI16x8Reg => VALUE.x86(Avx).arm(Arm::Neon),
            Self::PackedAbsI16x16Reg
            | Self::PackedAbsI32x8Reg
            | Self::PackedAbsI8x32Reg
            | Self::PackedAlignRightBytesU8x32Reg { .. }
            | Self::PackedBlendHalvesI256Reg
            | Self::PackedBroadcastGpr256 { .. }
            | Self::PackedMaterializeZero256
            | Self::PackedMovemaskU8x32Reg
            | Self::PackedNarrowI16x16ToU8x32Reg
            | Self::PackedNarrowPairInLanesI16x16ToU8x32Reg
            | Self::PackedPackI32x8ToI16x16Reg
            | Self::PackedPackInLanesI32x8ToI16x16Reg
            | Self::PackedPermute2x128I16x16Reg { .. }
            | Self::PackedPermuteVarI32x8Reg
            | Self::PackedShuffleBytesU8x32Reg
            | Self::PackedUnpackHighBytesU8x32Reg
            | Self::PackedUnpackHighDoublewordsI16x16Reg
            | Self::PackedUnpackHighQuadwordsI16x16Reg
            | Self::PackedUnpackHighWordsI16x16Reg
            | Self::PackedUnpackLowBytesU8x32Reg
            | Self::PackedUnpackLowDoublewordsI16x16Reg
            | Self::PackedUnpackLowQuadwordsI16x16Reg
            | Self::PackedUnpackLowWordsI16x16Reg
            | Self::PackedUsdotAddU8I8x32ToI32x8Reg
            | Self::PackedWidenHighInLanesU8x32Reg
            | Self::PackedWidenI16x8ToI32x8Reg
            | Self::PackedWidenLowInLanesU8x32Reg
            | Self::PackedWidenU8x16ToI16x16Reg
            | Self::PackedWidenU8x8ToI32x8Reg => VALUE.x86(Avx2),
            Self::PackedAddF32x16
            | Self::PackedExtract256Of512Reg { .. }
            | Self::PackedFmaF32x16
            | Self::PackedInsertHigh256Of512Reg
            | Self::PackedMaterializeZero512
            | Self::PackedMulF32x16
            | Self::Vpternlogd512 { .. } => VALUE.x86(Avx512f),
            Self::PackedWidenU8x32ToI16x32Reg => VALUE.x86(X86::Avx512bw),
            Self::Vpternlogd128 { .. } | Self::Vpternlogd256 { .. } => VALUE.x86(X86::Avx512vl),
            Self::PackedUsdotAddU8I8x64ToI32x16 => VALUE.x86(X86::Avx512Vnni),
            Self::PackedConvertF16x8ToF32x8Reg => VALUE.x86(X86::F16c).arm(Arm::Neon),
            Self::PackedConvertF32x8ToF16x8Reg => VALUE.x86(X86::F16c),
            Self::PackedConvertF16x4ToF32x4Reg | Self::PackedConvertF32x4ToF16x4Reg => {
                VALUE.x86(X86::F16c).arm(Arm::Neon)
            }
            Self::PackedFmaF32x8Reg => VALUE.x86(X86::Fma3),
            Self::PackedFmaF32x4Reg | Self::PackedFmaF64x2Reg => {
                VALUE.x86(X86::Fma3).arm(Arm::Neon)
            }
            Self::PackedClmulXorU64x2Reg => VALUE.x86(X86::Pclmulqdq).arm(Arm::Pmull),
            Self::PackedSseMaterializeZero => VALUE.x86(X86::Sse2),
            Self::PackedBroadcastGpr { .. } | Self::PackedFromGpr64ZeroExtend => {
                VALUE.x86(X86::Sse2).arm(Arm::Neon)
            }
            Self::PackedBitXorU32x4Reg | Self::PackedBitXorU64x2Reg => {
                XOR.cheap().x86(Avx).arm(Arm::Neon)
            }
            Self::PackedXorU8x32Reg => XOR.cheap().x86(Avx2),

            // Vector transfers and arithmetic with memory destinations.
            Self::PackedDeinterleave3U8x16
            | Self::PackedDeinterleave3U8x16MemToRegs
            | Self::PackedDeinterleave4U8x16
            | Self::PackedDeinterleave4U8x16MemToRegs
            | Self::PackedInterleave3U8x16
            | Self::PackedInterleave3U8x16RegsToMem
            | Self::PackedInterleave4U8x16
            | Self::PackedInterleave4U8x16RegsToMem
            | Self::PackedInterleave4U8x8
            | Self::PackedInterleave4U8x8RegsToMem
            | Self::PackedLoad128FramePair { .. }
            | Self::PackedLoad128Pair { .. }
            | Self::PackedStore128FramePair { .. }
            | Self::PackedStore128Streaming { .. }
            | Self::PackedStore128Pair { .. } => BLOCKED.arm(Arm::Neon),
            Self::PackedLoad256 { .. }
            | Self::PackedLoad256Frame { .. }
            | Self::PackedLoad256Indexed { .. }
            | Self::PackedStore256 { .. }
            | Self::PackedStore256Frame { .. }
            | Self::PackedStore256Indexed { .. } => BLOCKED.x86(Avx),
            Self::PackedUdotU8x16ToU32x4 => BLOCKED.x86(Avx).arm(Arm::DotProd),
            Self::PackedAbsDiffI16x8
            | Self::PackedAbsI16x8
            | Self::PackedAbsI32x4
            | Self::PackedAbsI8x16
            | Self::PackedAddF32x4
            | Self::PackedAddF64x2
            | Self::PackedAddI16x8
            | Self::PackedAddU32x4
            | Self::PackedAddU64x2
            | Self::PackedAddU8x16
            | Self::PackedAlignRightBytesU8x16 { .. }
            | Self::PackedAvgU16x8
            | Self::PackedAvgU8x16
            | Self::PackedBitAndI16x8
            | Self::PackedBitAndNotI16x8
            | Self::PackedBitAndNotU32x4
            | Self::PackedBitAndU32x4
            | Self::PackedBitAndU8x16
            | Self::PackedBitOrU32x4
            | Self::PackedBitOrU8x16
            | Self::PackedBitSelectF32x4
            | Self::PackedBitXorU32x4
            | Self::PackedBitXorU64x2
            | Self::PackedCmpEqF32x4
            | Self::PackedCmpEqF64x2
            | Self::PackedCmpEqI16x8
            | Self::PackedCmpEqU32x4
            | Self::PackedCmpEqU64x2
            | Self::PackedCmpEqU8x16
            | Self::PackedCmpGtI16x8
            | Self::PackedCmpGtI32x4
            | Self::PackedCmpGtI64x2
            | Self::PackedCmpGtI8x16
            | Self::PackedCmpLeF32x4
            | Self::PackedCmpLeF64x2
            | Self::PackedCmpLtF32x4
            | Self::PackedCmpLtF64x2
            | Self::PackedConcatU8x8
            | Self::PackedConvertF32x4ToI32x4Saturating
            | Self::PackedConvertI32x4ToF32x4
            | Self::PackedDivF32x4
            | Self::PackedDivF64x2
            | Self::PackedLoad32ZeroExtend { .. }
            | Self::PackedLoad32ZeroExtendIndexed
            | Self::PackedLoad64ZeroExtend { .. }
            | Self::PackedLoadI16x4ZeroExtend
            | Self::PackedMaxF32x4
            | Self::PackedMaxF64x2
            | Self::PackedMaxI16x8
            | Self::PackedMaxI32x4
            | Self::PackedMaxI8x16
            | Self::PackedMaxU16x8
            | Self::PackedMaxU32x4
            | Self::PackedMaxU8x16
            | Self::PackedMinF32x4
            | Self::PackedMinF64x2
            | Self::PackedMinI16x8
            | Self::PackedMinI32x4
            | Self::PackedMinI8x16
            | Self::PackedMinU16x8
            | Self::PackedMinU32x4
            | Self::PackedMinU8x16
            | Self::PackedMovemaskU32x4
            | Self::PackedMovemaskU64x2
            | Self::PackedMovemaskU8x16
            | Self::PackedMulAddBytesU8I8SatToI16x8
            | Self::PackedMulAddWordsToI32x4
            | Self::PackedMulF32x4
            | Self::PackedMulF64x2
            | Self::PackedMulHighI16x8
            | Self::PackedMulHighRoundScaleI16x8
            | Self::PackedMulHighU16x8
            | Self::PackedMulI16x8
            | Self::PackedMulI32x4
            | Self::PackedNarrowI16x8ToU8x4Saturating
            | Self::PackedNarrowI16x8ToU8x8Saturating
            | Self::PackedNarrowI32x4ToI16x4Saturating
            | Self::PackedNarrowPairI16x8ToU8x16Saturating
            | Self::PackedNegF32x4
            | Self::PackedPackI32x4PairToI16x8Saturating
            | Self::PackedRoundingShiftRightArithmeticI32x4 { .. }
            | Self::PackedSaturatingAddI16x8
            | Self::PackedSaturatingAddI8x16
            | Self::PackedSaturatingAddU16x8
            | Self::PackedSaturatingAddU8x16
            | Self::PackedSaturatingSubI16x8
            | Self::PackedSaturatingSubI8x16
            | Self::PackedSaturatingSubU16x8
            | Self::PackedSaturatingSubU8x16
            | Self::PackedSdotAddI8x16ToI32x4
            | Self::PackedShiftLeftBytesU8x16 { .. }
            | Self::PackedShiftLeftI16x8 { .. }
            | Self::PackedShiftLeftU32x4 { .. }
            | Self::PackedShiftLeftU64x2 { .. }
            | Self::PackedShiftRightArithmeticI16x8 { .. }
            | Self::PackedShiftRightArithmeticI32x4 { .. }
            | Self::PackedShiftRightBytesU8x16 { .. }
            | Self::PackedShiftRightLogicalI16x8 { .. }
            | Self::PackedShiftRightLogicalU32x4 { .. }
            | Self::PackedShiftRightLogicalU64x2 { .. }
            | Self::PackedShuffleGeneralI16x8 { .. }
            | Self::PackedShuffleI16x8 { .. }
            | Self::PackedShuffleU32x4 { .. }
            | Self::PackedSqrtF32x4
            | Self::PackedSqrtF64x2
            | Self::PackedStore32 { .. }
            | Self::PackedStore32Indexed
            | Self::PackedStore64 { .. }
            | Self::PackedSubF32x4
            | Self::PackedSubF64x2
            | Self::PackedSubI16x8
            | Self::PackedSubI32x4
            | Self::PackedSubU64x2
            | Self::PackedSubU8x16
            | Self::PackedTableLookup2U8x16
            | Self::PackedTblU8x16
            | Self::PackedUdotAddU8x16ToU32x4
            | Self::PackedUsdotAddU8I8x16ToI32x4
            | Self::PackedWidenAddHighU8x16ToI16x8
            | Self::PackedWidenAddLowU8x16ToI16x8
            | Self::PackedWidenAddU8x8ToI16x8
            | Self::PackedWidenDupU8x4ToI16x8
            | Self::PackedWidenHighI16x8ToI32x4
            | Self::PackedWidenI16x4ToI32x4
            | Self::PackedWidenLowI16x8ToI32x4
            | Self::PackedWidenU8x4ToI16x8
            | Self::PackedWidenU8x8ToI16x8 => BLOCKED.x86(Avx).arm(Arm::Neon),
            Self::PackedBroadcastLoad128To256 { .. } | Self::PackedBroadcastLoad64To256 { .. } => {
                BLOCKED.x86(Avx2)
            }
            Self::PackedLoad512 { .. }
            | Self::PackedLoad512Frame { .. }
            | Self::PackedStore512 { .. }
            | Self::PackedStore512Frame { .. } => BLOCKED.x86(Avx512f),
            Self::PackedAesDecryptLastRound
            | Self::PackedAesDecryptRound
            | Self::PackedAesEncryptLastRound
            | Self::PackedAesEncryptRound => BLOCKED.x86(X86::AesNi),
            Self::PackedFmaF32x4 | Self::PackedFmaF64x2 => BLOCKED.x86(X86::Fma3).arm(Arm::Neon),
            Self::PackedClmulStepU64x2 => BLOCKED.x86(X86::Pclmulqdq).arm(Arm::Pmull),
            Self::PackedSha256Message1 | Self::PackedSha256Message2 | Self::PackedSha256Rounds2 => {
                BLOCKED.x86(X86::ShaNi)
            }
            // These MOVD, MOVQ and MOVDQU forms allow legacy encodings.
            Self::PackedLoad32ScaledIndexed { .. } => BLOCKED.x86(X86::Sse2),
            Self::PackedLoad128 { .. }
            | Self::PackedLoad128Indexed { .. }
            | Self::PackedStore128 { .. }
            | Self::PackedStore128Indexed { .. }
            | Self::PackedLoad64ZeroExtendIndexed { .. }
            | Self::PackedStore64Indexed { .. }
            | Self::PackedLoad128Frame { .. }
            | Self::PackedStore128Frame { .. } => BLOCKED.x86(X86::Sse2).arm(Arm::Neon),
        };

        if let Some(vector) = self.vector_metadata() {
            properties.value_width = match vector.width_bits {
                VectorWidthBits::Bits64 => Scalar64,
                VectorWidthBits::Bits128 => OperandValueWidth::Vec128,
                VectorWidthBits::Bits256 => OperandValueWidth::Vec256,
                VectorWidthBits::Bits512 => OperandValueWidth::Vec512,
            };
        }

        let effect = self.effect();
        if !matches!(effect.memory, MemoryEffect::None)
            || effect.control_flow
            || effect.call_or_barrier
            || effect.may_trap
        {
            properties.is_pure_value_op = false;
            if matches!(properties.obligation_safety, AlwaysTotal) {
                properties.obligation_safety = MemoryOrBarrier;
            }
        }

        // Reuse admission's field-sensitive distinctions (spill vs local,
        // incoming vs mutable, literal vs other image references).
        use RematerializationClass as Class;
        properties.remat_tier = match effect.rematerialization {
            Class::None => properties.remat_tier,
            Class::MaterializeI64
            | Class::MaterializeScalarFloatImmediate
            | Class::PackedMaterializeZero
            | Class::PackedMaterializeZero256
            | Class::PackedMaterializeZero512 => RematTier::ZeroCostConstant,
            Class::LocalFrameAddress
            | Class::IncomingFrameAddress
            | Class::ByteLiteralImageAddress => RematTier::CheapAddress,
            Class::PackedBroadcastGpr => RematTier::CheapSingleAlu,
            Class::IncomingFrameLoad | Class::ReadOnlyPackedLoad => RematTier::ReadOnlyMemory,
        };
        properties
    }
}

#[cfg(test)]
mod tests {
    use super::super::effect_introspection::with_plain_instruction_groups;
    use super::super::{
        IntegerWordExtension, PackedFloatReduceOp, PackedIntReduceOp, SelectArmTransform,
    };
    use super::*;
    use crate::{
        FloatResultPolicyForm, FrameStorageSlotId, IeeeFloatArithmeticForm, LocalStorageSlotId,
        SelectI64Condition, SelectedCallTarget, SelectedImageAddressReference, ShiftDirection,
    };
    use SelectedInstructionKind as Kind;
    use optimization_core::AcceptedObligationFactIdentity;
    use semantic_vocabulary::{
        BoundaryMachineId, IntegerValue, MachineId, ObligationId, OperationId, PlaceId, ServiceId,
    };

    const INCOMING: FrameStorageSlotId = FrameStorageSlotId::Incoming {
        parameter_index: 0,
        abi_stack_byte_offset: 0,
    };

    fn check(kind: Kind) {
        let effect = kind.effect();
        let properties = kind.algebraic_properties();
        if properties.is_pure_value_op {
            assert_eq!(effect.memory, MemoryEffect::None, "{kind:?}");
            assert!(
                !effect.may_trap && !effect.call_or_barrier && !effect.control_flow,
                "{kind:?}"
            );
            assert_ne!(properties.value_width, OperandValueWidth::None, "{kind:?}");
        }
        if effect.pure_scalar_dce
            || effect.pure_packed_dce
            || effect.if_convert_pure
            || effect.licm_hoistable
        {
            assert!(properties.is_pure_value_op, "{kind:?}");
        }
        if effect.may_trap
            || effect.control_flow
            || effect.call_or_barrier
            || effect.memory != MemoryEffect::None
        {
            assert_ne!(properties.obligation_safety, AlwaysTotal, "{kind:?}");
        }
        if let Some(metadata) = kind.vector_metadata() {
            let expected = match metadata.width_bits {
                VectorWidthBits::Bits64 => Scalar64,
                VectorWidthBits::Bits128 => OperandValueWidth::Vec128,
                VectorWidthBits::Bits256 => OperandValueWidth::Vec256,
                VectorWidthBits::Bits512 => OperandValueWidth::Vec512,
            };
            assert_eq!(properties.value_width, expected, "{kind:?}");
            assert_eq!(
                effect.pure_packed_dce,
                effect.memory == MemoryEffect::None,
                "{kind:?}"
            );
            if metadata.requires_avx512 {
                assert!(
                    matches!(
                        properties.required_x86_feature,
                        Some(
                            X86::Avx512f
                                | X86::Avx512bw
                                | X86::Avx512dq
                                | X86::Avx512vl
                                | X86::Avx512Vnni
                        )
                    ),
                    "{kind:?}"
                );
            }
        } else if effect.pure_packed_dce {
            assert!(
                matches!(properties.value_width, Float32 | Float64),
                "{kind:?}"
            );
        }
        assert!(
            !(properties.idempotent && properties.self_inverse_to_zero),
            "{kind:?}"
        );
        assert!(
            !(properties.zero_absorbing && properties.zero_identity == ZeroIdentity::BothOperands),
            "{kind:?}"
        );
        assert!(
            !(properties.commutative && properties.zero_identity == ZeroIdentity::RightOnly),
            "{kind:?}"
        );
        if !properties.is_pure_value_op {
            assert!(
                !properties.commutative
                    && !properties.associative
                    && !properties.idempotent
                    && !properties.self_inverse_to_zero
                    && !properties.zero_absorbing,
                "{kind:?}"
            );
            assert_eq!(properties.zero_identity, ZeroIdentity::None, "{kind:?}");
        }

        let tier = properties.remat_tier;
        assert_eq!(
            tier == RematTier::ZeroCostConstant,
            kind.is_pure_constant_rematerialization(),
            "{kind:?}"
        );
        assert_eq!(
            tier == RematTier::ReadOnlyMemory,
            matches!(
                kind.rematerialization_class(),
                RematerializationClass::IncomingFrameLoad
                    | RematerializationClass::ReadOnlyPackedLoad
            ),
            "{kind:?}"
        );
        match tier {
            RematTier::ReadOnlyMemory => assert_eq!(effect.memory, MemoryEffect::Read, "{kind:?}"),
            RematTier::CheapAddress | RematTier::CheapSingleAlu | RematTier::ZeroCostConstant => {
                assert!(properties.is_pure_value_op, "{kind:?}");
                assert_eq!(properties.obligation_safety, AlwaysTotal, "{kind:?}");
            }
            RematTier::Never => assert_eq!(
                kind.rematerialization_class(),
                RematerializationClass::None,
                "{kind:?}"
            ),
        }
    }

    // Reuse the effect catalog for every plain variant. A newly added payload
    // needs a real constructor. The remaining slot, pointer and special forms
    // are supplied below. The exhaustive match also rejects missing or repeated
    // fixtures independently of the count.
    macro_rules! catalog {
        ($sample:ident; { $( [$( $extra:ident ),+] $fields:tt )+ };
            $( ($effect:ident, $schedule:ident) => [
                $( $variant:ident $({ $($named:tt)* })? $(( $($tuple:tt)* ))? ),+ $(,)?
            ]; )+) => {{
                let examples: [Kind; 665] = [
                    $( $( $sample!($variant), )+ )+
                    $( $( Kind::$extra $fields, )+ )+
                ];
                for kind in examples {
                    match kind {
                        $( $( Kind::$variant { .. } | )+ )+
                        $( $( Kind::$extra { .. } )|+ )|+ => check(kind),
                    }
                }
            }};
    }

    #[test]
    fn every_selected_kind_agrees_with_effects_and_width() {
        let local = LocalStorageSlotId::StructuralParameter {
            place: PlaceId::new(1).unwrap(),
        };
        let literal = SelectedImageAddressReference::ByteLiteral {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(1).unwrap(),
        };
        let target = SelectedCallTarget::Machine(MachineId::new(1).unwrap());
        let obligation = ObligationId::new(1).unwrap();
        let accepted_fact = AcceptedObligationFactIdentity::from_bytes([1; 32]);

        macro_rules! payloads {
            ($( [$( $name:ident ),+] $fields:tt )+) => {
                macro_rules! sample {
                    $( $( ($name) => { Kind::$name $fields }; )+ )+
                    (ExtendIntegerWord) => { Kind::ExtendIntegerWord(IntegerWordExtension { signed: true, bits: 17 }) };
                    ($unit:ident) => { Kind::$unit };
                }
            };
        }

        payloads! {
            [InvokeNoNormal, TailCall, CallUnit, CallScalar, CallAggregate] { target }
            [RegisterAccess] { operation: crate::RegisterOperation::PortRead }
            [InstalledInterruptCpuCheck, InstalledInterruptTaskCommit] { gdt_bytes: 0 }
            [InstalledInterruptTablePublication] { table_bytes: 0 }
            [PortWrite] { service: ServiceId::new(1).unwrap(), port: 0, value: 0 }
            [AccessorScalarAccess]
                { form: crate::AccessorScalarForm::ALL[0], contract: [0; 32], byte_offset: 0 }
            [AtomicAccess] { form: crate::AtomicForm::ALL[0] }
            [ScalarFloatCompareFlags] { format: IeeeFloatFormat::Binary32 }
            [FloatResultPolicy] { form: FloatResultPolicyForm::ALL[0] }
            [PackedShuffleI16x8, PackedShuffleGeneralI16x8, PackedShuffleI16x8Reg,
                PackedShuffleGeneralI16x8Reg] { lanes: [0, 1, 2, 3, 4, 5, 6, 7] }
            [PackedShiftRightArithmeticI16x8, PackedShiftRightArithmeticI32x4,
                PackedRoundingShiftRightArithmeticI32x4, PackedShiftLeftU32x4,
                PackedShiftRightLogicalU32x4, PackedShiftLeftI16x8,
                PackedShiftRightLogicalI16x8, PackedShiftLeftU64x2,
                PackedShiftRightLogicalU64x2, PackedShiftLeftBytesU8x16,
                PackedShiftRightBytesU8x16, PackedAlignRightBytesU8x16,
                PackedShiftRightArithmeticI16x8Reg, PackedShiftRightArithmeticI32x4Reg,
                PackedRoundingShiftRightArithmeticI32x4Reg, PackedVexShiftLeftU32x4Reg,
                PackedVexShiftRightArithmeticI32x4Reg, PackedShiftLeftU32x4Reg,
                PackedShiftRightLogicalU32x4Reg, PackedShiftLeftI16x8Reg,
                PackedShiftRightLogicalI16x8Reg, PackedShiftLeftU64x2Reg,
                PackedShiftRightLogicalU64x2Reg, PackedShiftLeftBytesU8x16Reg,
                PackedShiftRightBytesU8x16Reg, PackedAlignRightBytesU8x16Reg,
                PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg,
                PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
                PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg,
                PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg, PackedSraI16x16Reg,
                PackedSraI32x8Reg, PackedSllI32x8Reg, PackedSrlI32x8Reg, PackedSllI16x16Reg,
                PackedSrlI16x16Reg, PackedAlignRightBytesU8x32Reg,
                PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg,
                PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg] { count: 1 }
            [PackedExtract256Of512Reg] { high: false, linear_pack: false }
            [Vpternlogd128, Vpternlogd256, Vpternlogd512] { imm8: 0 }
            [PackedShuffleU32x4, PackedShuffleU32x4Reg] { control: 0 }
            [AddressOffset, AddMemI64] { byte_offset: 0 }
            [PackedLoad32ScaledIndexed, PackedLoad64ZeroExtendIndexed, PackedLoad128Indexed,
                PackedStore128Indexed, PackedLoad256Indexed, PackedStore256Indexed,
                PackedStore64Indexed] { byte_offset: 0, scale: 1 }
            [PackedLaneToGpr] { lane_bytes: 1, lane_index: 0, sign_extend: false }
            [MaterializeScalarFloatImmediate] { format: IeeeFloatFormat::Binary32, bits: 0 }
            [PackedDifferenceReg] { op: PackedDifferenceOp::AbsDiffU8x16 }
            [PackedSdotAddI8x32ToI32x8Reg] { vnni_encoding: Some(VnniEncoding::Evex) }
            [PackedAvxVnniDotAddU8I8x32Reg] { encoding: VnniEncoding::Vex }
            [PackedCmpF32x8Reg] { predicate: 0 }
            [PackedPermute2x128I16x16Reg] { imm: 0 }
            [PackedReduceIntReg] { op: PackedIntReduceOp::AddU8x16 }
            [PackedReduceFloatReg] { op: PackedFloatReduceOp::SumF32x4 }
            [ScanByteSequence] { predicate: crate::ByteSequencePredicate::NoNul }
            [LoadPacked, StorePacked] { byte_offset: 0, width: crate::PackedByteWidth::Three }
            [AddShiftedLeftI64, ShiftLeftI64Immediate, ShiftRightU64Immediate,
                ShiftRightI64Immediate, RotateRightI64Immediate, RotateRightI32Immediate] { shift: 1 }
            [ShiftedAluI64, ShiftedAluI32]
                { op: ShiftedAluOp::Add, shift_kind: ShiftDirection::Left, shift: 1 }
            [LoadIndexed] { byte_offset: 0, byte_size: 1, scale: 1, signed: false }
            [StoreIndexed] { byte_offset: 0, byte_size: 1, scale: 1 }
            [CompareMemI64] { byte_offset: 0, mem_on_left: false }
            [CompareMemI64Immediate]
                { immediate: IntegerValue::Signed(0), byte_offset: 0, byte_size: 1 }
            [CompareShiftedI64, CompareShiftedI32, TestShiftedI64, TestShiftedI32]
                { shift_kind: ShiftDirection::Left, shift: 1 }
            [CompareI64Immediate, WrappingSubtractI64Immediate] { immediate: IntegerValue::Signed(0) }
            [ConditionalCompareI64] { condition: SelectI64Condition::Equal, nzcv: 0 }
            [ConditionalCompareI64Immediate]
                { immediate: 0, condition: SelectI64Condition::Equal, nzcv: 0 }
            [MaterializeI64] { value: IntegerValue::Signed(0) }
            [ExactDivideU64, ExactRemainderU64, WrappingRemainderI64, WrappingDivideI64,
                ExactDivideI64, ExactRemainderI64, ExactShiftLeftI64, ExactShiftRightI64,
                ExactShiftRightU64, ExactAddI64, ExactSubtractI64, ExactMultiplyI64]
                { obligation, accepted_fact }
            [SaturatingAdd, SaturatingSubtract, SaturatingMultiply] { carrier: SaturatingCarrier::I64 }
            [SaturatingDivide, SaturatingRemainder]
                { carrier: SaturatingCarrier::I64, obligation, accepted_fact }
            [TrappingInteger] { form: TrappingForm::ALL[0] }
            [Bmi2WrappingShiftI64] { direction: Bmi2ShiftDirection::Left }
            [Bmi2ExactShiftI64]
                { direction: Bmi2ShiftDirection::Left, obligation, accepted_fact }
            [ExactAddI64Immediate, ExactSubtractI64Immediate]
                { immediate: IntegerValue::Signed(0), obligation, accepted_fact }
            [ExactMultiplyI64Immediate] { immediate: 0, obligation, accepted_fact }
            [WrappingMultiplyI64Immediate] { immediate: 0 }
            [BitwiseAndI64Mask] { width: 1 }
            [ExtractBitsU64] { shift: 1, width: 1 }
            [WrappingAddI64Immediate] { offset: 0 }
            [BitwiseAndI64Immediate, BitwiseOrI64Immediate, BitwiseXorI64Immediate] { mask: 0 }
            [ReturnAggregate] { fragment_count: 1 }
            [NormalizedForeignCall] { boundary: BoundaryMachineId::new(1).unwrap(), ordinal: 0 }
            [SelectTransformedI64]
                { condition: SelectI64Condition::Equal, transform: SelectArmTransform::Invert }
            [SelectI64] { condition: SelectI64Condition::Equal }
        }
        with_plain_instruction_groups!(catalog, sample, {
            [StreamingCopy] {}
            [NearestIeeeFloatArithmetic, ScalarFloatBinaryReg, ScalarFloatUnaryReg,
                ScalarFloatCompareReg] { form: IeeeFloatArithmeticForm::ALL[0] }
            [PackedIntegerBinary512] { operation: IntegerBinary512::Xor }
            [PackedIntegerUnary512] { operation: IntegerUnary512::AbsWord }
            [PackedBroadcastGpr512, PackedLoadInteger512, PackedStoreInteger512,
                PackedBroadcastGpr256] { lane_bytes: 1 }
            [PackedLoad128, PackedStore128, PackedStore128Streaming, PackedLoad64ZeroExtend,
                PackedStore64, PackedLoad32ZeroExtend, PackedStore32, PackedLoad128Pair,
                PackedLoad512, PackedLoad256, PackedStore512, PackedStore256,
                PackedBroadcastLoad64To256, PackedBroadcastLoad128To256, Load64, Load64Pair,
                Store64Pair, Load8, Load16, Load32] { byte_offset: 0 }
            [PackedStore128Pair] { byte_offset: 0, streaming: false }
            [PackedBroadcastGpr] { lane_bytes: 1, half_width: false }
            [PackedSseBinary128Reg] { operation: SseIntegerOp::And }
            [PackedSseUnary128Reg] { operation: SseUnaryOp::AbsDoublewords }
            [HostedWriteByteI32, SaveFloatingControl, RestoreFloatingControl] { slot: local }
            [Store] { byte_offset: 0, byte_size: 1 }
            [Store64, Load8Frame, Load16Frame, Load32Frame, Load64Frame, Store8Frame,
                Store16Frame, Store32Frame, PackedLoad256Frame, PackedLoad512Frame,
                PackedLoad128Frame, PackedStore256Frame, PackedStore512Frame,
                PackedStore128Frame, PackedLoad128FramePair, PackedStore128FramePair,
                LoadFloat64Frame, StoreFloat64Frame, FrameAddress] { slot: INCOMING, byte_offset: 0 }
            [ImageAddress] { reference: literal }
        });
    }

    #[test]
    fn metadata_is_small_copyable_and_const() {
        const ADDITION: AlgebraicProperties = Kind::WrappingAddI64.algebraic_properties();
        fn require_copy<Value: Copy>() {}
        require_copy::<AlgebraicProperties>();
        assert!(size_of::<AlgebraicProperties>() <= 16);
        assert_eq!(ADDITION.zero_identity, ZeroIdentity::BothOperands);
    }

    #[test]
    fn integer_laws_distinguish_wrapping_saturating_and_asymmetric_operations() {
        for kind in [
            Kind::WrappingAddI64,
            Kind::PackedAddI16x8Reg,
            Kind::PackedAddI64x4Reg,
            Kind::PackedSseBinary128Reg {
                operation: SseIntegerOp::AddWords,
            },
            Kind::PackedIntegerBinary512 {
                operation: IntegerBinary512::AddQword,
            },
        ] {
            let properties = kind.algebraic_properties();
            assert!(properties.commutative && properties.associative, "{kind:?}");
            assert_eq!(properties.zero_identity, ZeroIdentity::BothOperands);
        }
        for kind in [
            Kind::BitwiseAndI64,
            Kind::PackedBitAndI16x8Reg,
            Kind::PackedMinU8x32Reg,
        ] {
            let properties = kind.algebraic_properties();
            assert!(
                properties.associative
                    && properties.commutative
                    && properties.idempotent
                    && properties.zero_absorbing
            );
        }
        for kind in [
            Kind::BitwiseXorI64,
            Kind::PackedXorU8x32Reg,
            Kind::PackedIntegerBinary512 {
                operation: IntegerBinary512::Xor,
            },
        ] {
            let properties = kind.algebraic_properties();
            assert!(
                properties.self_inverse_to_zero && properties.commutative && properties.associative
            );
        }
        for kind in [
            Kind::Bmi1AndnI64,
            Kind::PackedBitAndNotU32x4Reg,
            Kind::PackedAndNotU8x32Reg,
            Kind::PackedIntegerBinary512 {
                operation: IntegerBinary512::AndNot,
            },
        ] {
            let properties = kind.algebraic_properties();
            assert!(
                properties.self_inverse_to_zero
                    && properties.zero_absorbing
                    && !properties.commutative
            );
        }
        for kind in [
            Kind::WrappingSubtractI64,
            Kind::PackedSubI16x16Reg,
            Kind::PackedSaturatingSubU8x16Reg,
        ] {
            let properties = kind.algebraic_properties();
            assert!(properties.self_inverse_to_zero && !properties.commutative);
            assert_eq!(properties.zero_identity, ZeroIdentity::RightOnly);
        }
        for carrier in SaturatingCarrier::ALL {
            let properties = Kind::SaturatingAdd { carrier }.algebraic_properties();
            assert_eq!(properties.associative, !carrier.is_signed());
        }
        assert!(
            !Kind::PackedSaturatingAddI8x32Reg
                .algebraic_properties()
                .associative
        );
        assert!(
            Kind::PackedSaturatingAddU8x32Reg
                .algebraic_properties()
                .associative
        );
        let average = Kind::PackedAvgU16x8Reg.algebraic_properties();
        assert!(average.commutative && average.idempotent && !average.associative);
        let shifted = Kind::ShiftedAluI64 {
            op: ShiftedAluOp::BitwiseXor,
            shift_kind: ShiftDirection::Left,
            shift: 1,
        }
        .algebraic_properties();
        assert!(!shifted.commutative && !shifted.self_inverse_to_zero);
        assert_eq!(shifted.zero_identity, ZeroIdentity::RightOnly);
        let mixed = Kind::PackedMulAddBytesU8I8SatToI16x16Reg.algebraic_properties();
        assert!(mixed.zero_absorbing && !mixed.commutative);
        let pair = Kind::PackedDifferenceReg {
            op: PackedDifferenceOp::AccumulatePairsU8x16,
        }
        .algebraic_properties();
        assert!(!pair.commutative && !pair.self_inverse_to_zero);
    }

    #[test]
    fn ieee_forms_preserve_operand_order_and_traps() {
        for form in IeeeFloatArithmeticForm::ALL {
            let kind = Kind::NearestIeeeFloatArithmetic { form };
            check(kind);
            let directed = form.operation.rounding_direction().is_some();
            let trapping = crate::ieee_float_arithmetic_is_trapping(form);
            assert_eq!(kind.may_trap(), trapping || directed, "{form:?}");
            assert_eq!(kind.is_call_or_barrier(), directed);
            if matches!(
                form.operation,
                IeeeFloatArithmeticOperation::TruncateToInteger {
                    domain: IeeeFloatToIntegerDomain::Exact,
                    ..
                }
            ) {
                assert_eq!(
                    kind.algebraic_properties().obligation_safety,
                    MemoryOrBarrier
                );
            }
            assert_eq!(
                kind.algebraic_properties().is_pure_value_op,
                !trapping && !directed
            );
            assert_eq!(
                kind.algebraic_properties().value_width,
                float_width(form.format)
            );
        }
        for form in FloatResultPolicyForm::ALL {
            let kind = Kind::FloatResultPolicy { form };
            check(kind);
            assert_eq!(kind.may_trap(), form.can_trap());
            assert!(kind.clobbers_flags());
            assert_eq!(
                kind.algebraic_properties().is_pure_value_op,
                !form.can_trap()
            );
        }
        for kind in [
            Kind::PackedAddF32x4Reg,
            Kind::PackedMinF32x8Reg,
            Kind::PackedMaxF64x2Reg,
            Kind::PackedMulF32x16,
            Kind::PackedSubF32x8Reg,
            Kind::PackedSseBinary128Reg {
                operation: SseIntegerOp::AddFloat32,
            },
            Kind::PackedSseBinary128Reg {
                operation: SseIntegerOp::MulFloat32,
            },
            Kind::PackedSseBinary128Reg {
                operation: SseIntegerOp::SubFloat32,
            },
        ] {
            let properties = kind.algebraic_properties();
            assert!(
                !properties.commutative
                    && !properties.associative
                    && !properties.idempotent
                    && !properties.self_inverse_to_zero
                    && !properties.zero_absorbing
            );
            assert_eq!(properties.zero_identity, ZeroIdentity::None);
        }
    }

    #[test]
    fn guards_require_a_representable_signed_quotient_even_for_remainder() {
        let obligation = ObligationId::new(1).unwrap();
        let accepted_fact = AcceptedObligationFactIdentity::from_bytes([1; 32]);
        for kind in [
            Kind::ExactDivideI64 {
                obligation,
                accepted_fact,
            },
            Kind::ExactRemainderI64 {
                obligation,
                accepted_fact,
            },
        ] {
            assert_eq!(
                kind.algebraic_properties().obligation_safety,
                ExactIntArithmetic { signed: true }
            );
        }
        for kind in [
            Kind::ExactDivideU64 {
                obligation,
                accepted_fact,
            },
            Kind::WrappingRemainderI64 {
                obligation,
                accepted_fact,
            },
        ] {
            assert_eq!(
                kind.algebraic_properties().obligation_safety,
                DivisionByNonZero
            );
        }
        for form in TrappingForm::ALL {
            let kind = Kind::TrappingInteger { form };
            check(kind);
            let safety = kind.algebraic_properties().obligation_safety;
            assert_eq!(
                kind.algebraic_properties().requires_shift_result_proof,
                matches!(form.operation, TrappingOperation::ShiftLeft)
            );
            match form.operation {
                TrappingOperation::ShiftLeft | TrappingOperation::ShiftRight => assert_eq!(
                    safety,
                    ShiftCountBelowWidth {
                        width_bits: form.carrier.bits() as u8
                    }
                ),
                TrappingOperation::Divide | TrappingOperation::Remainder
                    if !form.carrier.is_signed() =>
                {
                    assert_eq!(safety, DivisionByNonZero)
                }
                TrappingOperation::Add
                | TrappingOperation::Subtract
                | TrappingOperation::Multiply
                | TrappingOperation::Convert { .. }
                | TrappingOperation::Divide
                | TrappingOperation::Remainder => assert_eq!(
                    safety,
                    ExactIntArithmetic {
                        signed: form.carrier.is_signed()
                    }
                ),
            }
        }
        let exact = Kind::ExactMultiplyI64 {
            obligation,
            accepted_fact,
        }
        .algebraic_properties();
        assert!(exact.commutative && !exact.associative);
        assert_eq!(exact.obligation_safety, ExactIntArithmetic { signed: true });
        let shift = Kind::Bmi2ExactShiftI64 {
            direction: Bmi2ShiftDirection::Left,
            obligation,
            accepted_fact,
        };
        assert!(shift.algebraic_properties().requires_shift_result_proof);
        assert!(
            !Kind::ExactShiftRightI64 {
                obligation,
                accepted_fact
            }
            .algebraic_properties()
            .requires_shift_result_proof
        );
        assert_eq!(
            shift.algebraic_properties().obligation_safety,
            ShiftCountBelowWidth { width_bits: 64 }
        );
        assert_eq!(
            Kind::WrappingShiftLeftI64
                .algebraic_properties()
                .obligation_safety,
            AlwaysTotal
        );
    }

    #[test]
    fn features_and_width_follow_the_encoding() {
        let half = Kind::PackedBroadcastGpr {
            lane_bytes: 2,
            half_width: true,
        };
        check(half);
        assert_eq!(half.algebraic_properties().value_width, Scalar64);
        for (kind, feature) in [
            (Kind::PackedLoad128 { byte_offset: 0 }, X86::Sse2),
            (Kind::PackedSseMaterializeZero, X86::Sse2),
            (Kind::PackedMaterializeZero, X86::Avx),
            (Kind::PackedFromGpr64Pair, X86::Avx),
            (Kind::PackedMaterializeZero256, X86::Avx2),
            (Kind::PackedMaterializeZero512, X86::Avx512f),
        ] {
            assert_eq!(
                kind.algebraic_properties().required_x86_feature,
                Some(feature),
                "{kind:?}"
            );
        }
        for (encoding, feature) in [
            (None, X86::Avx2),
            (Some(VnniEncoding::Vex), X86::AvxVnni),
            (Some(VnniEncoding::Evex), X86::Avx512Vnni),
        ] {
            let kind = Kind::PackedSdotAddI8x32ToI32x8Reg {
                vnni_encoding: encoding,
            };
            check(kind);
            assert_eq!(
                kind.algebraic_properties().required_x86_feature,
                Some(feature)
            );
        }
        for (operation, feature) in [
            (IntegerBinary512::AddByte, X86::Avx512bw),
            (IntegerBinary512::CmpEqQword, X86::Avx512dq),
            (IntegerBinary512::AddDword, X86::Avx512f),
        ] {
            let kind = Kind::PackedIntegerBinary512 { operation };
            check(kind);
            assert_eq!(kind.requires_avx512dq(), feature == X86::Avx512dq);
            assert_eq!(
                kind.algebraic_properties().required_x86_feature,
                Some(feature)
            );
        }
        assert_eq!(
            Kind::PackedUdotU8x16ToU32x4Reg
                .algebraic_properties()
                .required_aarch64_feature,
            Some(Arm::DotProd)
        );
        assert_eq!(
            Kind::Bmi1AndnI64
                .algebraic_properties()
                .required_x86_feature,
            Some(X86::Bmi1)
        );
    }

    #[test]
    fn rematerialization_respects_storage_and_register_dependencies() {
        let spill = FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
            register: crate::VirtualRegisterId(0),
        });
        let local = FrameStorageSlotId::Local(LocalStorageSlotId::StructuralParameter {
            place: PlaceId::new(1).unwrap(),
        });
        for (slot, address, load) in [
            (INCOMING, RematTier::CheapAddress, RematTier::ReadOnlyMemory),
            (local, RematTier::CheapAddress, RematTier::Never),
            (spill, RematTier::Never, RematTier::Never),
        ] {
            let frame = Kind::FrameAddress {
                slot,
                byte_offset: 0,
            };
            let read = Kind::Load64Frame {
                slot,
                byte_offset: 0,
            };
            assert_eq!(frame.algebraic_properties().remat_tier, address);
            assert_eq!(read.algebraic_properties().remat_tier, load);
        }
        assert_eq!(
            Kind::PackedLoad128 { byte_offset: 0 }
                .algebraic_properties()
                .remat_tier,
            RematTier::ReadOnlyMemory
        );
        assert_eq!(
            Kind::Load64 { byte_offset: 0 }
                .algebraic_properties()
                .remat_tier,
            RematTier::Never
        );
        assert_eq!(
            Kind::BitwiseOrI64.algebraic_properties().remat_tier,
            RematTier::CheapSingleAlu
        );
        assert_eq!(
            Kind::PackedSseMaterializeZero.rematerialization_class(),
            RematerializationClass::PackedMaterializeZero
        );
        assert!(Kind::PackedSseMaterializeZero.is_licm_safe());
        assert!(Kind::PackedSseMaterializeZero.is_pure_constant_rematerialization());
        for kind in [
            Kind::MultiplyAddI64,
            Kind::ByteViewAddress,
            Kind::AddShiftedLeftI64 { shift: 2 },
        ] {
            assert!(kind.is_if_convert_pure());
        }
        for kind in [
            Kind::MaterializeBooleanEqual,
            Kind::SelectI64 {
                condition: SelectI64Condition::Equal,
            },
            Kind::VZeroUpper,
        ] {
            assert!(!kind.algebraic_properties().is_pure_value_op);
        }
    }
}
