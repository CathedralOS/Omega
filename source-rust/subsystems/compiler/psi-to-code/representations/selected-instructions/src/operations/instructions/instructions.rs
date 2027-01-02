// Selected instruction vocabulary (`SelectedInstruction`, `SelectedInstructionKind`),
// closed form families (`AccessorScalarForm`, `FloatResultPolicyForm`,
// `IeeeFloatArithmeticForm`, `PackedByteWidth`), and canonical AArch64 immediate
// materialization recipes.
//
// Each `SelectedInstruction` binds a dense `SelectedInstructionId`, a
// `SelectedInstructionKind`, a `RegisterConstraintKey`, explicit virtual-register
// `SelectedOperand` rows, implicit physical unit uses/defs/clobbers, and
// copy-on-write `SelectedInstructionProvenance`. The AArch64 scalar-float,
// logical-immediate, and 64-bit constant materialization helpers live here so
// instruction selection and the AArch64 encoder agree on exact word counts and
// encodings without duplicating bit-mask search logic.

// Scope boundary: this module owns the instruction representation, pattern
// macros, and exhaustive static classifiers (`effect_introspection`,
// `slot_introspection`). Physical register assignment, frame layout, and target
// byte emission belong to downstream allocator and encoder crates.

// Provenance: exhaustive effect and frame-slot introspection live in
// `effect_introspection.rs` and `slot_introspection.rs`, both of which enforce
// `#![deny(clippy::wildcard_enum_match_arm)]`. Exhaustive ARMv8-A logical
// immediate round-trip tests live at the bottom of this file.

mod algebraic_properties;
mod effect_introspection;
mod evex;
mod operand_list;
mod scheduling_class;
mod slot_introspection;
mod vector_metadata;
pub use algebraic_properties::{
    AlgebraicProperties, ObligationSafety, OperandValueWidth, RematTier, ZeroIdentity,
};
pub use effect_introspection::{InstructionEffect, MemoryEffect, RematerializationClass};
pub use operand_list::SelectedOperands;
pub use register_model::RegisterUnitList;
pub use scheduling_class::InstructionSchedulingClass;
pub use slot_introspection::{FrameSlotAccess, FrameSlotAccessKind, InstructionSlotRef};
pub use vector_metadata::{VectorMemoryRole, VectorOpMetadata, VectorWidthBits};

use crate::SaturatingCarrier;
use crate::{AccessorContractHandle, ExactFactHandle, ImageAddressHandle, SelectedInt64Immediate};
use crate::{MachineAlternativeFamily, MachineAlternativeKey, MachineSemanticKind};
use crate::{SelectedInstructionId, SelectedInstructionProvenance, SelectedOperand};
use register_model::RegisterConstraintKey;
use semantic_vocabulary::{MachineId, ObligationId, OperationId, PlaceId};

/// Shift direction for x86-64 BMI2 3-operand variable shifts (`shlx`/`shrx`/`sarx`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Bmi2ShiftDirection {
    Left,
    RightLogical,
    RightArithmetic,
}

impl Bmi2ShiftDirection {
    pub const fn as_u8(self) -> u8 {
        match self {
            Self::Left => 0,
            Self::RightLogical => 1,
            Self::RightArithmetic => 2,
        }
    }
}

/// Two-operand SSE instructions that overwrite their left XMM input.
/// Doubleword multiplication and min/max require SSE4.1. Float ops require SSE1; others require SSE2.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SseIntegerOp {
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
    And,
    Or,
    Xor,
    AddFloat32,
    SubFloat32,
    MulFloat32,
    SadUnsignedBytes,
    UnpackLowDoublewords,
    UnpackLowQuadwords,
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

/// Non-destructive legacy SSE unary instructions (`dst = op(src)`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SseUnaryOp {
    SplatFloat32,
    SwapQuadwords,
    AbsWords,
    AbsDoublewords,
    SignExtendWordsToDoublewords,
    ZeroExtendBytesToWords,
    ZeroExtendBytesToDoublewords,
}

/// Two vector operands and a vector result. Pair accumulation widens adjacent
/// lanes of the first operand before adding them to the second.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedDifferenceOp {
    AbsDiffU8x16,
    AbsDiffU16x8,
    AbsDiffI32x4,
    AbsDiffU32x4,
    AccumulatePairsU8x16,
    AccumulatePairsU16x8,
    AccumulatePairsI16x8,
}

/// Parameterized horizontal integer lane reduction producing a zero-extended 32-bit GPR result.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedIntReduceOp {
    AddU8x16,
    MinU8x16,
    MaxU8x16,
    AddI16x8,
    MinI16x8,
    MaxI16x8,
    MinU16x8,
    MaxU16x8,
    AddI32x4,
    MinI32x4,
    MaxI32x4,
    MinU32x4,
    MaxU32x4,
    WidenAddU16x8,
    SseAddI32x4,
}

/// Parameterized horizontal IEEE-754 float lane reduction producing the scalar result in lane 0.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedFloatReduceOp {
    SumF32x4,
    MinF32x4,
    MaxF32x4,
    SumF64x2,
    MinF64x2,
    MaxF64x2,
}

/// 64-bit integer ALU operation eligible for AArch64 shifted-register fusion.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ShiftedAluOp {
    Add,
    Subtract,
    BitwiseAnd,
    BitwiseOr,
    BitwiseXor,
}

/// Shift direction for AArch64 shifted-register ALU operands (`0..=63`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ShiftDirection {
    Left,
    RightUnsigned,
    RightSigned,
}

/// An integer narrower than a general-purpose register, with its exact extension.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerWordExtension {
    signed: bool,
    bits: u8,
}

impl IntegerWordExtension {
    pub fn for_integer(integer: semantic_vocabulary::ClosedIntegerType) -> Option<Self> {
        if integer.carrier() != semantic_vocabulary::IntegerCarrier::Fixed
            || !(1..64).contains(&integer.bits())
        {
            return None;
        }
        Some(Self {
            signed: integer.sign() == semantic_vocabulary::IntegerSign::Signed,
            bits: integer.bits() as u8,
        })
    }

    pub fn is_signed(self) -> bool {
        self.signed
    }
    pub fn bits(self) -> u8 {
        self.bits
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedInstruction {
    pub id: SelectedInstructionId,
    pub kind: SelectedInstructionKind,
    pub constraint: RegisterConstraintKey, // Key into the target's register-constraint catalog row.
    pub operands: SelectedOperands,        // Ordered by dense `operand` index `0..operands.len()`.
    pub implicit_uses: RegisterUnitList,
    pub implicit_defs: RegisterUnitList,
    pub clobbers: RegisterUnitList,
    pub provenance: SelectedInstructionProvenance,
}

pub fn instruction_position(
    instructions: &[SelectedInstruction],
    id: SelectedInstructionId,
) -> Option<usize> {
    instructions
        .iter()
        .position(|instruction| instruction.id == id)
}

impl SelectedInstruction {
    pub fn operand(&self, operand: u16) -> Option<&SelectedOperand> {
        self.operands
            .iter()
            .find(|candidate| candidate.operand == operand)
    }

    /// Virtual registers read by this instruction (`Use` and `UseDef` operands).
    pub fn vreg_uses(&self) -> impl Iterator<Item = crate::VirtualRegisterId> + '_ {
        self.operands
            .iter()
            .filter(|operand| operand.access.reads())
            .map(|operand| operand.virtual_register)
    }

    /// Virtual registers written by this instruction (`Def` and `UseDef` operands).
    pub fn vreg_defs(&self) -> impl Iterator<Item = crate::VirtualRegisterId> + '_ {
        self.operands
            .iter()
            .filter(|operand| operand.access.writes())
            .map(|operand| operand.virtual_register)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SelectArmTransform {
    Increment,
    Invert,
    Negate,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SelectI64Condition {
    Equal,
    NotEqual,
    U64LessThan,
    I64LessThan,
    U64GreaterOrEqual,
    I64GreaterOrEqual,
    U64LessOrEqual,
    I64LessOrEqual,
    U64GreaterThan,
    I64GreaterThan,
}

impl SelectI64Condition {
    pub const fn from_conditional_branch(kind: SelectedInstructionKind) -> Option<Self> {
        // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for conditional branches.
        #[allow(clippy::wildcard_enum_match_arm)]
        match kind {
            SelectedInstructionKind::ConditionalBranchZero => Some(Self::Equal),
            SelectedInstructionKind::ConditionalBranchNonZero => Some(Self::NotEqual),
            SelectedInstructionKind::ConditionalBranchU64LessThan => Some(Self::U64LessThan),
            SelectedInstructionKind::ConditionalBranchI64LessThan => Some(Self::I64LessThan),
            SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual => {
                Some(Self::U64GreaterOrEqual)
            }
            SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual => {
                Some(Self::I64GreaterOrEqual)
            }
            SelectedInstructionKind::ConditionalBranchU64LessOrEqual => Some(Self::U64LessOrEqual),
            SelectedInstructionKind::ConditionalBranchU64GreaterThan => Some(Self::U64GreaterThan),
            _ => None,
        }
    }

    pub const fn from_materialize_boolean(kind: SelectedInstructionKind) -> Option<Self> {
        // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for boolean materializers.
        #[allow(clippy::wildcard_enum_match_arm)]
        match kind {
            SelectedInstructionKind::MaterializeBooleanEqual => Some(Self::Equal),
            SelectedInstructionKind::MaterializeBooleanNotEqual => Some(Self::NotEqual),
            SelectedInstructionKind::MaterializeBooleanU64LessThan => Some(Self::U64LessThan),
            SelectedInstructionKind::MaterializeBooleanI64LessThan => Some(Self::I64LessThan),
            SelectedInstructionKind::MaterializeBooleanU64LessOrEqual => Some(Self::U64LessOrEqual),
            SelectedInstructionKind::MaterializeBooleanI64LessOrEqual => Some(Self::I64LessOrEqual),
            _ => None,
        }
    }

    pub const fn invert(self) -> Self {
        match self {
            Self::Equal => Self::NotEqual,
            Self::NotEqual => Self::Equal,
            Self::U64LessThan => Self::U64GreaterOrEqual,
            Self::U64GreaterOrEqual => Self::U64LessThan,
            Self::I64LessThan => Self::I64GreaterOrEqual,
            Self::I64GreaterOrEqual => Self::I64LessThan,
            Self::U64LessOrEqual => Self::U64GreaterThan,
            Self::U64GreaterThan => Self::U64LessOrEqual,
            Self::I64LessOrEqual => Self::I64GreaterThan,
            Self::I64GreaterThan => Self::I64LessOrEqual,
        }
    }

    /// Condition that holds for `cmp(rhs, lhs)` whenever `self` holds for `cmp(lhs, rhs)`.
    pub const fn swap_operands(self) -> Self {
        match self {
            Self::Equal => Self::Equal,
            Self::NotEqual => Self::NotEqual,
            Self::U64LessThan => Self::U64GreaterThan,
            Self::U64GreaterThan => Self::U64LessThan,
            Self::U64LessOrEqual => Self::U64GreaterOrEqual,
            Self::U64GreaterOrEqual => Self::U64LessOrEqual,
            Self::I64LessThan => Self::I64GreaterThan,
            Self::I64GreaterThan => Self::I64LessThan,
            Self::I64LessOrEqual => Self::I64GreaterOrEqual,
            Self::I64GreaterOrEqual => Self::I64LessOrEqual,
        }
    }

    /// Four-bit AArch64 NZCV value (N=8, Z=4, C=2, V=1) for which `self` evaluates true.
    pub const fn aarch64_nzcv_true(self) -> u8 {
        match self {
            Self::Equal => 0b0100,
            Self::NotEqual => 0b0000,
            Self::U64LessThan => 0b0000,
            Self::U64GreaterOrEqual => 0b0010,
            Self::U64LessOrEqual => 0b0100,
            Self::U64GreaterThan => 0b0010,
            Self::I64LessThan => 0b1000,
            Self::I64GreaterOrEqual => 0b0000,
            Self::I64LessOrEqual => 0b0100,
            Self::I64GreaterThan => 0b0000,
        }
    }

    /// Four-bit AArch64 NZCV value (N=8, Z=4, C=2, V=1) for which `self` evaluates false.
    pub const fn aarch64_nzcv_false(self) -> u8 {
        self.invert().aarch64_nzcv_true()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectedCallTarget {
    Machine(MachineId),
    Callable {
        contract: semantic_vocabulary::CallableContractId,
    },
}

impl SelectedCallTarget {
    pub const fn from_native(target: target_vocabulary::AbstractCallTarget) -> Self {
        match target {
            target_vocabulary::AbstractCallTarget::Machine(machine) => Self::Machine(machine),
            target_vocabulary::AbstractCallTarget::Callable { contract, .. } => {
                Self::Callable { contract }
            }
        }
    }

    pub const fn machine(self) -> Option<MachineId> {
        match self {
            Self::Machine(machine) => Some(machine),
            Self::Callable { .. } => None,
        }
    }

    /// A machine descriptor has one target-owned code-address cell at offset 0.
    pub const fn indirect_code_offset(self) -> Option<u64> {
        match self {
            Self::Machine(_) => None,
            Self::Callable { .. } => Some(0),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SelectedImageAddressReference {
    PrivateFunction {
        identity: function_identity::MachineFunctionIdentity,
    },
    NativeCodeLayout {
        machine: MachineId,
    },
    RetainedEntryStorageStart,
    ByteLiteral {
        operation: OperationId,
        place: PlaceId,
    },
    InlinedByteLiteral {
        owner: MachineId,
        operation: OperationId,
        place: PlaceId,
    },
    MachineDescriptor {
        descriptor: semantic_vocabulary::MachineDescriptorId,
    },
}

impl SelectedImageAddressReference {
    pub fn encode_identity(self, bytes: &mut Vec<u8>) {
        match self {
            Self::MachineDescriptor { descriptor } => {
                bytes.push(5);
                crate::codec_bytes::push_encoded(bytes, descriptor.get().to_le_bytes());
            }
            Self::PrivateFunction { identity } => {
                bytes.push(4);
                crate::codec_bytes::push_encoded(bytes, identity.to_bytes());
            }
            Self::RetainedEntryStorageStart => bytes.push(3),
            Self::ByteLiteral { operation, place } => {
                bytes.push(0);
                crate::codec_bytes::push_encoded(bytes, operation.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, place.get().to_le_bytes());
            }
            Self::InlinedByteLiteral {
                owner,
                operation,
                place,
            } => {
                bytes.push(6);
                crate::codec_bytes::push_encoded(bytes, owner.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, operation.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, place.get().to_le_bytes());
            }
            Self::NativeCodeLayout { machine } => {
                bytes.push(2);
                crate::codec_bytes::push_encoded(bytes, machine.get().to_le_bytes());
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntegerBinary512 {
    AddByte,
    SubByte,
    AddWord,
    SubWord,
    AddDword,
    SubDword,
    AddUnsignedWordSaturating,
    SubUnsignedWordSaturating,
    MinUnsignedWord,
    MaxUnsignedWord,
    AddQword,
    SubQword,
    AddSignedByteSaturating,
    SubSignedByteSaturating,
    MinSignedByte,
    MaxSignedByte,
    AddUnsignedByteSaturating,
    SubUnsignedByteSaturating,
    AddSignedWordSaturating,
    SubSignedWordSaturating,
    MinUnsignedByte,
    MaxUnsignedByte,
    AverageUnsignedByte,
    MinSignedWord,
    MaxSignedWord,
    MinSignedDword,
    MaxSignedDword,
    MulLowWord,
    MulLowDword,
    MulHighRoundScaleWord,
    MulAddWords,
    MulAddBytesSaturating,
    PackUnsignedBytes,
    PackSignedWords,
    And,
    AndNot,
    Or,
    Xor,
    CmpEqByte,
    CmpGtSignedByte,
    CmpEqWord,
    CmpGtSignedWord,
    CmpEqDword,
    CmpGtSignedDword,
    CmpEqQword,
    CmpGtSignedQword,
}

impl IntegerBinary512 {
    /// Whether lowering this 512-bit operation requires `AVX512DQ`
    /// (`vpmovm2d` / `vpmovm2q`).
    pub const fn requires_avx512dq(self) -> bool {
        matches!(
            self,
            Self::CmpEqDword | Self::CmpGtSignedDword | Self::CmpEqQword | Self::CmpGtSignedQword
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntegerUnary512 {
    AbsByte,
    AbsWord,
    AbsDword,
    LeftWord(u8),
    RightWord(u8),
    RightArithmeticWord(u8),
    LeftDword(u8),
    RightDword(u8),
    RightArithmeticDword(u8),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VnniEncoding {
    Vex,
    Evex,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[rustfmt::skip]
pub enum SelectedInstructionKind {
    InvokeNoNormal { target: SelectedCallTarget },
    TailCall { target: SelectedCallTarget },
    RegisterAccess { operation: terminal_psi::RegisterOperation },
    InstalledInterruptCpuCheck { gdt_bytes: u32 },
    InstalledInterruptTaskCommit { gdt_bytes: u32 },
    InstalledInterruptTablePublication { table_bytes: u32 },
    PortWrite {
        // Publication needs the declared service as well as the encoded operands.
        service: semantic_vocabulary::ServiceId,
        port: u16,
        value: u8,
    },
    AccessorScalarAccess {
        form: crate::AccessorScalarForm,
        contract: AccessorContractHandle,
        byte_offset: u32,
    },
    AtomicFence,
    AtomicAccess { form: crate::AtomicForm },
    NearestIeeeFloatArithmetic { form: crate::IeeeFloatArithmeticForm },
    ScalarFloatBinaryReg { form: crate::IeeeFloatArithmeticForm },
    ScalarFloatUnaryReg { form: crate::IeeeFloatArithmeticForm },
    ScalarFloatCompareReg { form: crate::IeeeFloatArithmeticForm },
    /// Copy a 64-bit scalar IEEE-754 floating-point register (`FLOAT64` -> `FLOAT64`),
    /// eliding to 0 bytes when source and destination receive the same physical register.
    CopyFloat64,
    /// Compare two scalar IEEE-754 floats in `VECTOR128` registers and set
    /// architectural condition flags directly (`fcmp d_lhs, d_rhs` / `fcmp s_lhs, s_rhs`)
    /// for a fused conditional branch terminator.
    ScalarFloatCompareFlags { format: semantic_vocabulary::IeeeFloatFormat },
    FloatResultPolicy { form: crate::FloatResultPolicyForm },
    Crash,
    PrivilegedCrash,
    PackedLoadI16x4ZeroExtend,
    PackedAesEncryptRound,
    PackedAesEncryptLastRound,
    PackedAesDecryptRound,
    PackedAesDecryptLastRound,
    PackedSha256Message1,
    PackedSha256Message2,
    PackedIntegerBinary512 { operation: IntegerBinary512 },
    PackedIntegerUnary512 { operation: IntegerUnary512 },
    PackedInsertHigh256Of512Reg,
    PackedExtract256Of512Reg { high: bool, linear_pack: bool },
    PackedWidenU8x32ToI16x32Reg,
    PackedBroadcastGpr512 { lane_bytes: u8 },
    PackedAddF32x16,
    PackedMulF32x16,
    PackedUsdotAddU8I8x64ToI32x16,
    Vpternlogd128 { imm8: u8 },
    Vpternlogd256 { imm8: u8 },
    Vpternlogd512 { imm8: u8 },
    PackedFmaF32x16,
    PackedSha256Rounds2,
    PackedDeinterleave3U8x16,
    PackedInterleave3U8x16,
    PackedDeinterleave4U8x16,
    PackedInterleave4U8x16,
    PackedInterleave4U8x8,
    PackedCmpEqU8x16,
    PackedMovemaskU8x16,
    PackedLoad128 { byte_offset: u32 },
    PackedStore128 { byte_offset: u32 },
    PackedStore128Streaming { byte_offset: u32 },
    PackedUsdotAddU8I8x16ToI32x4,
    PackedLoad64ZeroExtend { byte_offset: u32 },
    PackedStore64 { byte_offset: u32 },
    PackedLoad32ZeroExtend { byte_offset: u32 },
    PackedStore32 { byte_offset: u32 },
    PackedLoad32ZeroExtendIndexed,
    PackedLoad32ScaledIndexed { byte_offset: i32, scale: u8 },
    PackedStore32Indexed,
    PackedLoad64ZeroExtendIndexed { byte_offset: i32, scale: u8 },
    PackedLoad128Indexed { byte_offset: i32, scale: u8 },
    PackedStore128Indexed { byte_offset: i32, scale: u8 },
    PackedLoad256Indexed { byte_offset: i32, scale: u8 },
    PackedStore256Indexed { byte_offset: i32, scale: u8 },
    PackedStore64Indexed { byte_offset: i32, scale: u8 },
    PackedLoad128Pair { byte_offset: u32 },
    PackedStore128Pair { byte_offset: u32, streaming: bool },
    PackedMaterializeZero,
    PackedFromGpr64ZeroExtend,
    PackedBroadcastGpr { lane_bytes: u8, half_width: bool },
    PackedToGpr64,
    PackedHighToGpr64,
    /// Copies one constant-index lane of a 128-bit vector register into a
    /// general register (`umov` / `smov` on AArch64). `lane_bytes` is 1, 2, 4,
    /// or 8 and `lane_index * lane_bytes < 16`; `sign_extend` selects the
    /// sign-extending form, which exists only for 1-, 2-, and 4-byte lanes.
    PackedLaneToGpr {
        lane_bytes: u8,
        lane_index: u8,
        sign_extend: bool,
    },
    PackedMovemaskU8x16Reg,
    PackedMovemaskU8x32Reg,
    PackedMovemaskU32x4Reg,
    PackedMovemaskU64x2Reg,
    Float64ToVector128,
    Vector128ToFloat64,
    MaterializeScalarFloatImmediate { format: semantic_vocabulary::IeeeFloatFormat, bits: u64 },
    PackedFromGpr64Pair,
    PackedAddI16x8Reg,
    PackedSubI16x8Reg,
    PackedShiftRightArithmeticI16x8Reg { count: u8 },
    PackedShuffleI16x8Reg { lanes: [u8; 8] },
    PackedWidenU8x8ToI16x8Reg,
    PackedWidenHighU8x16ToI16x8Reg,
    PackedNarrowI16x8ToU8x8SaturatingReg,
    PackedAddU8x16Reg,
    PackedMinI16x8Reg,
    PackedCmpGtI16x8Reg,
    PackedBitAndI16x8Reg,
    PackedBitAndNotI16x8Reg,
    PackedAddU32x4Reg,
    PackedUdotU8x16ToU32x4Reg,
    PackedBitXorU64x2Reg,
    PackedClmulStepU64x2Reg,
    PackedClmulProductU64x2Reg { lanes: u8 },
    PackedUnaryRoundReg { round: crate::PackedUnaryRound },
    PackedBinaryRoundReg { round: crate::PackedBinaryRound },
    PackedTernaryRoundReg { round: crate::PackedTernaryRound },
    PackedClmulXorU64x2Reg,
    PackedAddF32x4Reg,
    PackedSubF32x4Reg,
    PackedMulF32x4Reg,
    PackedFmaF32x4Reg,
    PackedFmaF64x2Reg,
    PackedTableLookup2U8x16Reg,
    PackedAbsDiffI16x8Reg,
    PackedDifferenceReg { op: PackedDifferenceOp },
    PackedBitSelectI16x8Reg,
    PackedMulI16x8Reg,
    PackedTblU8x16Reg,
    PackedSanitizeTblIndicesU8x16Reg,
    PackedTblU8x16RawReg,
    PackedBitOrU8x16Reg,
    PackedMulI32x4Reg,
    PackedShiftRightArithmeticI32x4Reg { count: u8 },
    PackedWidenI16x4ToI32x4Reg,
    PackedNarrowI32x4ToI16x4SaturatingReg,
    PackedNarrowI32x4ToI16x4WrappingReg,
    PackedSubI32x4Reg,
    PackedPackI32x4PairToI16x8SaturatingReg,
    PackedNarrowPairI16x8ToU8x16SaturatingReg,
    PackedWidenDupU8x4ToI16x8Reg,
    PackedRoundingShiftRightArithmeticI32x4Reg { count: u8 },
    PackedWidenLowI16x8ToI32x4Reg,
    PackedWidenHighI16x8ToI32x4Reg,
    PackedCmpEqU8x16Reg,
    PackedCmpGtI8x16Reg,
    PackedBitAndU8x16Reg,
    PackedVexShiftLeftU32x4Reg { count: u8 },
    PackedVexShiftRightArithmeticI32x4Reg { count: u8 },
    PackedShiftLeftU32x4Reg { count: u8 },
    PackedShiftRightLogicalU32x4Reg { count: u8 },
    PackedShiftLeftI16x8Reg { count: u8 },
    PackedShiftRightLogicalI16x8Reg { count: u8 },
    PackedShiftLeftU64x2Reg { count: u8 },
    PackedShiftRightLogicalU64x2Reg { count: u8 },
    PackedShiftLeftBytesU8x16Reg { count: u8 },
    PackedShiftRightBytesU8x16Reg { count: u8 },
    PackedAlignRightBytesU8x16Reg { count: u8 },
    PackedShuffleU32x4Reg { control: u8 },
    PackedBitAndU32x4Reg,
    PackedBitAndNotU32x4Reg,
    PackedBitXorU32x4Reg,
    PackedBitOrU32x4Reg,
    PackedSubU8x16Reg,
    PackedMinU8x16Reg,
    PackedMaxU8x16Reg,
    PackedCmpEqU32x4Reg,
    PackedCmpGtI32x4Reg,
    PackedDivF32x4Reg,
    PackedAddF64x2Reg,
    PackedSubF64x2Reg,
    PackedMulF64x2Reg,
    PackedDivF64x2Reg,
    PackedMinF32x4Reg,
    PackedMaxF32x4Reg,
    PackedMinF64x2Reg,
    PackedMaxF64x2Reg,
    PackedNegF32x4Reg,
    PackedBitSelectF32x4Reg,
    PackedCmpEqF32x4Reg,
    PackedCmpLtF32x4Reg,
    PackedCmpLeF32x4Reg,
    PackedCmpEqF64x2Reg,
    PackedCmpLtF64x2Reg,
    PackedCmpLeF64x2Reg,
    PackedMulHighI16x8Reg,
    PackedMulHighRoundScaleI16x8Reg,
    PackedMulHighRoundScaleI16x8RawReg,
    PackedAddU64x2Reg,
    PackedSubU64x2Reg,
    PackedMaxI16x8Reg,
    PackedCmpEqI16x8Reg,
    PackedSaturatingAddU8x16Reg,
    PackedSaturatingSubU8x16Reg,
    PackedSaturatingAddI8x16Reg,
    PackedSaturatingSubI8x16Reg,
    PackedSaturatingAddI16x8Reg,
    PackedSaturatingSubI16x8Reg,
    PackedSaturatingAddU16x8Reg,
    PackedSaturatingSubU16x8Reg,
    PackedMinI8x16Reg,
    PackedMaxI8x16Reg,
    PackedMinU16x8Reg,
    PackedMaxU16x8Reg,
    PackedMinI32x4Reg,
    PackedMaxI32x4Reg,
    PackedMinU32x4Reg,
    PackedMaxU32x4Reg,
    PackedAvgU8x16Reg,
    PackedAvgU16x8Reg,
    PackedMulHighU16x8Reg,
    PackedMulAddWordsToI32x4Reg,
    PackedMulAddBytesU8I8SatToI16x8Reg,
    PackedCmpEqU64x2Reg,
    PackedCmpGtI64x2Reg,
    PackedAbsI16x8Reg,
    PackedAbsI8x16Reg,
    PackedAbsI32x4Reg,
    PackedSqrtF32x4Reg,
    PackedSqrtF64x2Reg,
    PackedConvertI32x4ToF32x4Reg,
    PackedConvertF16x4ToF32x4Reg,
    PackedConvertF32x4ToF16x4Reg,
    PackedConvertF32x4ToI32x4SaturatingReg,
    PackedMulAddI32x4Reg,
    PackedMulSubI32x4Reg,
    PackedMulAddI16x8Reg,
    PackedMulSubI16x8Reg,
    PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count: u8 },
    PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: u8 },
    PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: u8 },
    PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: u8 },
    PackedCopy128Reg,
    VZeroUpper,
    PackedLoadInteger512 { lane_bytes: u8 },
    PackedStoreInteger512 { lane_bytes: u8 },
    PackedLoad512 { byte_offset: u32 },
    PackedLoad256 { byte_offset: u32 },
    PackedStore512 { byte_offset: u32 },
    PackedStore256 { byte_offset: u32 },
    /// `vpxor ymm, ymm, ymm`: zero-input 256-bit all-zero vector materialization.
    PackedMaterializeZero256,
    /// Zero a full ZMM register with VPXORD.
    PackedMaterializeZero512,
    /// `vmovq xmm, gpr` + `vpbroadcast{b,w,d,q} ymm, xmm`: broadcast a GPR lane
    /// (`lane_bytes` in `{1, 2, 4, 8}`) across all 32 bytes of a 256-bit vector.
    PackedBroadcastGpr256 { lane_bytes: u8 },
    /// `vpbroadcastq ymm, m64`: one eight-byte load repeated into all four quadwords.
    PackedBroadcastLoad64To256 { byte_offset: u32 },
    /// `vbroadcasti128 ymm, m128`: one sixteen-byte load repeated into both lanes.
    PackedBroadcastLoad128To256 { byte_offset: u32 },
    PackedCopy512Reg,
    PackedCopy256Reg,
    PackedSplatF32x8Reg,
    PackedAddF32x8Reg,
    PackedSubF32x8Reg,
    PackedMulF32x8Reg,
    PackedFmaF32x8Reg,
    PackedSdotAddI8x32ToI32x8Reg { vnni_encoding: Option<VnniEncoding> },
    PackedUsdotAddU8I8x32ToI32x8Reg,
    PackedAvxVnniDotAddU8I8x32Reg { encoding: VnniEncoding },
    PackedConvertF16x8ToF32x8Reg,
    PackedConvertF32x8ToF16x8Reg,
    PackedHsumF32x8ToF32Reg,
    PackedAddI16x16Reg,
    PackedSubI16x16Reg,
    PackedMaddI16x16ToI32x8Reg,
    PackedAddI32x8Reg,
    PackedSubI32x8Reg,
    PackedMulI32x8Reg,
    PackedPackI32x8ToI16x16Reg,
    PackedNarrowI16x16ToU8x32Reg,
    PackedSraI16x16Reg { count: u8 },
    PackedSraI32x8Reg { count: u8 },
    PackedSllI32x8Reg { count: u8 },
    PackedMinI32x8Reg,
    PackedMaxI32x8Reg,
    PackedSrlI32x8Reg { count: u8 },
    PackedPermuteVarI32x8Reg,
    PackedMinI16x16Reg,
    PackedMaxI16x16Reg,
    PackedSllI16x16Reg { count: u8 },
    PackedSrlI16x16Reg { count: u8 },
    PackedMinF32x8Reg,
    PackedMaxF32x8Reg,
    PackedConvertF32x8ToI32x8SaturatingReg,
    PackedConvertI32x8ToF32x8Reg,
    PackedCmpGtI16x16Reg,
    PackedCmpF32x8Reg { predicate: u8 },
    PackedAndNotU8x32Reg,
    PackedAbsDiffI16x16Reg,
    PackedWidenU8x16ToI16x16Reg,
    PackedWidenI16x8ToI32x8Reg,
    PackedAddU8x32Reg,
    PackedSubU8x32Reg,
    PackedSaturatingAddU8x32Reg,
    PackedSaturatingSubU8x32Reg,
    PackedSaturatingAddI16x16Reg,
    PackedSaturatingSubI16x16Reg,
    PackedXorU8x32Reg,
    PackedAndU8x32Reg,
    PackedOrU8x32Reg,
    PackedSaturatingAddI8x32Reg,
    PackedSaturatingAddU16x16Reg,
    PackedSaturatingSubU16x16Reg,
    PackedCmpEqI16x16Reg,
    PackedAddI64x4Reg,
    PackedSubI64x4Reg,
    PackedCmpEqI64x4Reg,
    PackedCmpGtI64x4Reg,
    PackedSaturatingSubI8x32Reg,
    PackedMinI8x32Reg,
    PackedMaxI8x32Reg,
    PackedCmpGtI8x32Reg,
    PackedMinU8x32Reg,
    PackedShuffleBytesU8x32Reg,
    PackedMaxU8x32Reg,
    PackedEqualU8x32Reg,
    PackedUnpackLowWordsI16x16Reg,
    PackedUnpackHighWordsI16x16Reg,
    PackedPackInLanesI32x8ToI16x16Reg,
    PackedUnpackLowDoublewordsI16x16Reg,
    PackedUnpackHighDoublewordsI16x16Reg,
    PackedUnpackLowQuadwordsI16x16Reg,
    PackedUnpackHighQuadwordsI16x16Reg,
    PackedNarrowPairInLanesI16x16ToU8x32Reg,
    PackedBlendHalvesI256Reg,
    PackedInsertHigh128Of256Reg,
    PackedExtractLow128Of256Reg,
    PackedExtractHigh128Of256Reg,
    PackedWidenLowInLanesU8x32Reg,
    PackedWidenHighInLanesU8x32Reg,
    PackedMulI16x16Reg,
    PackedMulHighI16x16Reg,
    PackedMulHighRoundScaleI16x16Reg,
    PackedMulHighRoundScaleI16x16RawReg,
    PackedMulAddBytesU8I8SatToI16x16Reg,
    PackedAlignRightBytesU8x32Reg { count: u8 },
    PackedPermute2x128I16x16Reg { imm: u8 },
    PackedWidenU8x8ToI32x8Reg,
    PackedUnpackLowBytesU8x32Reg,
    PackedUnpackHighBytesU8x32Reg,
    PackedUnpackLowBytesU8x16Reg,
    PackedUnpackHighBytesU8x16Reg,
    PackedConcatU8x8Reg,
    PackedWidenAddU8x8ToI16x8Reg,
    PackedWidenAddHighU8x16ToI16x8Reg,
    PackedWidenMulU8x8ToU16x8Reg,
    PackedWidenMulHighU8x16ToU16x8Reg,
    PackedWidenMulAddU8x8ToU16x8Reg,
    PackedWidenMulAddHighU8x16ToU16x8Reg,
    PackedWidenMulI16x4ToI32x4Reg,
    PackedWidenMulHighI16x8ToI32x4Reg,
    PackedWidenMulAddI16x4ToI32x4Reg,
    PackedWidenMulAddHighI16x8ToI32x4Reg,
    PackedWidenMulI32x2ToI64x2Reg,
    PackedWidenMulHighI32x4ToI64x2Reg,
    PackedWidenMulU32x2ToU64x2Reg,
    PackedWidenMulHighU32x4ToU64x2Reg,
    PackedWidenMulAddI32x2ToI64x2Reg,
    PackedWidenMulAddHighI32x4ToI64x2Reg,
    PackedWidenMulAddU32x2ToU64x2Reg,
    PackedWidenMulAddHighU32x4ToU64x2Reg,
    PackedUdotAddU8x16ToU32x4Reg,
    PackedSdotAddI8x16ToI32x4Reg,
    PackedUsdotAddU8I8x16ToI32x4Reg,
    PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count: u8 },
    PackedCmpGeU16x8Reg,
    PackedCmpGtU16x8Reg,
    PackedSubHalvingU16x8Reg,
    PackedShiftLanesI16x8Reg,
    PackedShiftLanesU16x8Reg,
    /// Shift each halfword left by the unsigned low 64 bits of the count vector.
    /// Counts of 16 or more zero every lane.
    PackedShiftLeftUniformI16x8Reg,
    PackedVexShiftLeftUniformI16x8Reg,
    PackedSseBinary128Reg { operation: SseIntegerOp },
    PackedSseUnary128Reg { operation: SseUnaryOp },
    PackedSseMaterializeZero,
    PackedSadU8x32Reg,
    PackedAbsI8x32Reg,
    PackedAbsI16x16Reg,
    PackedAbsI32x8Reg,
    PackedMinU16x16Reg,
    PackedMaxU16x16Reg,
    PackedMinU32x8Reg,
    PackedMaxU32x8Reg,
    PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: u8 },
    PackedAbsF32x4Reg,
    PackedAbsF64x2Reg,
    PackedNegF64x2Reg,
    PackedReduceIntReg { op: PackedIntReduceOp },
    PackedReduceFloatReg { op: PackedFloatReduceOp },
    PackedShuffleGeneralI16x8Reg { lanes: [u8; 8] },
    PackedDeinterleave3U8x16MemToRegs,
    PackedInterleave3U8x16RegsToMem,
    PackedDeinterleave4U8x16MemToRegs,
    PackedInterleave4U8x16RegsToMem,
    PackedInterleave4U8x8RegsToMem,
    CopyBytes,
    VectorCopyBytes,
    StreamingCopy,
    ZeroBytes,
    VectorZeroBytes,
    LoadEncodedScalar,
    StoreEncodedScalar,
    ScanByteSequence { predicate: terminal_psi::ByteSequencePredicate },
    CompareByteSequences,
    LoadPacked { byte_offset: u32, width: PackedByteWidth },
    StorePacked { byte_offset: u32, width: PackedByteWidth },
    HostedExitProcessI32,
    HostedWriteByteI32 { slot: crate::SelectedLocalSlot },
    Store { byte_offset: u32, byte_size: u8 },
    AddressOffset { byte_offset: u32 },
    ByteViewAddress,
    /// Add a left-shifted 64-bit register to a base register:
    /// `destination = base.wrapping_add(index << shift)`.
    /// On AArch64 (`shift` in `1..=63`) this encodes as `add Xd, Xn, Xm, lsl #shift`;
    /// on x86-64 (`shift` in `1..=3`) as `lea rDst, [rBase + rIdx * (1 << shift)]`.
    AddShiftedLeftI64 { shift: u8 },
    /// `destination = addend.wrapping_add(lhs.wrapping_mul(rhs))`.
    /// Operands are `[lhs, rhs, addend, destination]`; on AArch64 this encodes as
    /// `madd Xd, Xn, Xm, Xa`.
    MultiplyAddI64,
    /// AArch64 64-bit ALU operation with a shifted second register operand:
    /// `destination = op(lhs, shift(rhs, shift))` for `0 <= shift <= 63`.
    /// Operands are `[lhs, rhs, destination]`.
    ShiftedAluI64 {
        op: ShiftedAluOp,
        shift_kind: ShiftDirection,
        shift: u8,
    },
    /// The low 32 bits of the ALU result, zero-extended into the GPR carrier.
    ShiftedAluI32 { op: ShiftedAluOp, shift_kind: ShiftDirection, shift: u8 },
    Load8Indexed,
    Load16Indexed,
    Load32Indexed,
    Load64Indexed,
    LoadIndexed {
        byte_offset: i32,
        byte_size: u8,
        scale: u8,
        signed: bool,
    },
    StoreIndexed {
        byte_offset: i32,
        byte_size: u8,
        scale: u8,
    },
    CompareMemI64 { byte_offset: i32, mem_on_left: bool },
    CompareMemI64Immediate {
        immediate: SelectedInt64Immediate,
        byte_offset: i32,
        byte_size: u8,
    },
    AddMemI64 { byte_offset: i32 },
    Load64 { byte_offset: u32 },
    Load64Pair { byte_offset: u32 },
    Store64Pair { byte_offset: u32 },
    Load8 { byte_offset: u32 },
    Load16 { byte_offset: u32 },
    Load32 { byte_offset: u32 },
    Store64 { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    Load8Frame { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    Load16Frame { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    Load32Frame { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    Load64Frame { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    Store8Frame { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    Store16Frame { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    Store32Frame { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    PackedLoad256Frame { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    PackedLoad512Frame { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    PackedLoad128Frame { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    PackedStore256Frame { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    PackedStore512Frame { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    PackedStore128Frame { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    PackedLoad128FramePair { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    PackedStore128FramePair { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    LoadFloat64Frame { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    StoreFloat64Frame { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    FrameAddress { slot: crate::SelectedFrameSlot, byte_offset: u32 },
    ImageAddress { reference: ImageAddressHandle },
    CallUnit { target: SelectedCallTarget },
    CompareI64Zero,
    CompareI64,
    CompareShiftedI64 { shift_kind: ShiftDirection, shift: u8 },
    CompareShiftedI32 { shift_kind: ShiftDirection, shift: u8 },
    TestShiftedI64 { shift_kind: ShiftDirection, shift: u8 },
    TestShiftedI32 { shift_kind: ShiftDirection, shift: u8 },
    CompareI64Immediate { immediate: SelectedInt64Immediate },
    ConditionalCompareI64 { condition: SelectI64Condition, nzcv: u8 },
    ConditionalCompareI64Immediate {
        immediate: u8,
        condition: SelectI64Condition,
        nzcv: u8,
    },
    MaterializeI64 { value: SelectedInt64Immediate },
    ExactDivideU64 { obligation: ObligationId, accepted_fact: ExactFactHandle },
    ExactRemainderU64 { obligation: ObligationId, accepted_fact: ExactFactHandle },
    WrappingRemainderI64 {
        obligation: ObligationId,
        accepted_fact: ExactFactHandle,
    },
    WrappingDivideI64 { obligation: ObligationId, accepted_fact: ExactFactHandle },
    ExactDivideI64 { obligation: ObligationId, accepted_fact: ExactFactHandle },
    ExactRemainderI64 { obligation: ObligationId, accepted_fact: ExactFactHandle },
    MultiplyHighU64,
    MultiplyHighI64,
    SaturatingAdd { carrier: SaturatingCarrier },
    SaturatingSubtract { carrier: SaturatingCarrier },
    SaturatingDivide {
        carrier: SaturatingCarrier,
        obligation: ObligationId,
        accepted_fact: ExactFactHandle,
    },
    SaturatingRemainder {
        carrier: SaturatingCarrier,
        obligation: ObligationId,
        accepted_fact: ExactFactHandle,
    },
    SaturatingMultiply { carrier: SaturatingCarrier },
    TrappingInteger { form: crate::TrappingForm },
    WrappingAddI64,
    WrappingSubtractI64,
    WrappingMultiplyI64,
    CopyI64,
    Bmi1AndnI64,
    Bmi1BlsrI64,
    Bmi2BzhiU64,
    BitwiseAndI64,
    BitwiseOrI64,
    BitwiseXorI64,
    BitwiseNotI64,
    LzcntU64,
    LzcntU32,
    // BSR and BSF leave the destination undefined for zero. These forms
    // require a nonzero proof at the source use in the final selected CFG.
    LeadingZerosNonZeroU64,
    LeadingZerosNonZeroU32,
    TrailingZerosNonZeroU64,
    TrailingZerosNonZeroU32,
    Bmi1TrailingZerosU64,
    Bmi1TrailingZerosU32,
    TrailingZerosU64,
    TrailingZerosU32,
    LeadingZerosU64,
    LeadingZerosU32,
    SwapBytesU64,
    SwapBytesU32,
    CountOnesU64,
    CountOnesU32,
    Sse42CountOnesU64,
    Sse42CountOnesU32,
    WrappingShiftLeftI64,
    WrappingShiftRightI64,
    WrappingShiftRightU64,
    Bmi2WrappingShiftI64 { direction: Bmi2ShiftDirection },
    Bmi2ExactShiftI64 {
        direction: Bmi2ShiftDirection,
        obligation: ObligationId,
        accepted_fact: ExactFactHandle,
    },
    ExactShiftLeftI64 { obligation: ObligationId, accepted_fact: ExactFactHandle },
    ExactShiftRightI64 {
        obligation: ObligationId,
        accepted_fact: ExactFactHandle,
    },
    ExactShiftRightU64 {
        obligation: ObligationId,
        accepted_fact: ExactFactHandle,
    },
    Float32ToBits,
    Float64ToBits,
    BitsToFloat32,
    BitsToFloat64,
    ZeroExtendU8,
    ZeroExtendU32,
    ZeroExtendU16,
    /// Extend the low semantic bits to the full general-purpose register.
    ExtendIntegerWord(IntegerWordExtension),
    SignExtendI8,
    SignExtendI16,
    SignExtendI32,
    ExactAddI64 { obligation: ObligationId, accepted_fact: ExactFactHandle },
    ExactSubtractI64 { obligation: ObligationId, accepted_fact: ExactFactHandle },
    ExactMultiplyI64 { obligation: ObligationId, accepted_fact: ExactFactHandle },
    ExactAddI64Immediate {
        immediate: SelectedInt64Immediate,
        obligation: ObligationId,
        accepted_fact: ExactFactHandle,
    },
    /// The multiplier is sign-extended to 64 bits by the instruction.
    ExactMultiplyI64Immediate {
        immediate: i32,
        obligation: ObligationId,
        accepted_fact: ExactFactHandle,
    },
    WrappingMultiplyI64Immediate { immediate: i32 },
    ExactSubtractI64Immediate {
        immediate: SelectedInt64Immediate,
        obligation: ObligationId,
        accepted_fact: ExactFactHandle,
    },
    WrappingSubtractI64Immediate { immediate: SelectedInt64Immediate },
    ShiftLeftI64Immediate { shift: u8 },
    ShiftRightU64Immediate { shift: u8 },
    ShiftRightI64Immediate { shift: u8 },
    RotateRightI64Immediate { shift: u8 },
    RotateRightI32Immediate { shift: u8 },
    BitwiseAndI64Mask { width: u8 },
    ExtractBitsU64 { shift: u8, width: u8 },
    WrappingAddI64Immediate { offset: i32 },
    BitwiseAndI64Immediate { mask: u64 },
    BitwiseOrI64Immediate { mask: u64 },
    BitwiseXorI64Immediate { mask: u64 },
    ConditionalBranchNonZero,
    ConditionalBranchZero,
    BranchIfNonZeroI64,
    BranchIfZeroI64,
    ConditionalBranchU64LessThan,
    ConditionalBranchI64LessThan,
    ConditionalBranchU64GreaterOrEqual,
    ConditionalBranchI64GreaterOrEqual,
    ConditionalBranchU64LessOrEqual,
    ConditionalBranchU64GreaterThan,
    Jump,
    ReturnScalar,
    ReturnAggregate { fragment_count: u8 },
    ReturnUnit,
    CallScalar { target: SelectedCallTarget },
    NormalizedForeignCall { boundary: semantic_vocabulary::BoundaryMachineId, ordinal: u32 },
    CallAggregate { target: SelectedCallTarget },
    MaterializeBooleanEqual,
    MaterializeBooleanNotEqual,
    MaterializeBooleanU64LessThan,
    MaterializeBooleanI64LessThan,
    MaterializeBooleanU64LessOrEqual,
    MaterializeBooleanI64LessOrEqual,
    SelectTransformedI64 { condition: SelectI64Condition, transform: SelectArmTransform },
    SelectI64 { condition: SelectI64Condition },
    SaveFloatingControl { slot: crate::SelectedLocalSlot },
    RestoreFloatingControl { slot: crate::SelectedLocalSlot },
}

/// The exact catalog family and the addressing it selects, before register assignment.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IndexedMemory {
    pub family: MachineAlternativeFamily,
    pub byte_offset: i32,
    pub byte_size: u8,
    pub scale: u8,
    pub signed: bool,
}

impl IndexedMemory {
    pub fn is_store(self) -> bool {
        self.family == MachineAlternativeFamily::StoreIndexed
    }
}

impl SelectedInstructionKind {
    /// Normalize a whole-byte payload load to its semantic integer width.
    pub fn case_payload_extension(
        scalar_type: semantic_vocabulary::ClosedScalarType,
    ) -> Option<SelectedInstructionKind> {
        let semantic_vocabulary::ClosedScalarType::Integer(integer) = scalar_type else {
            return None;
        };
        if !matches!(integer.bits(), 8 | 16 | 32 | 64) {
            return IntegerWordExtension::for_integer(integer)
                .map(SelectedInstructionKind::ExtendIntegerWord);
        }
        if integer.sign() != semantic_vocabulary::IntegerSign::Signed {
            return None;
        }
        match integer.bits() {
            8 => Some(SelectedInstructionKind::SignExtendI8),
            16 => Some(SelectedInstructionKind::SignExtendI16),
            32 => Some(SelectedInstructionKind::SignExtendI32),
            _ => None,
        }
    }
    pub const fn is_indexed_load(self) -> bool {
        matches!(
            self,
            Self::Load8Indexed
                | Self::Load16Indexed
                | Self::Load32Indexed
                | Self::Load64Indexed
                | Self::LoadIndexed { .. }
        )
    }

    /// Resolve natural scaling once. Targets can further restrict scale and displacement.
    pub fn indexed_memory(self) -> Option<IndexedMemory> {
        use MachineAlternativeFamily as Family;
        let natural = |family, width| IndexedMemory {
            family,
            byte_offset: 0,
            byte_size: width,
            scale: width,
            signed: false,
        };
        // Only the indexed subset of the selection catalog has these operands.
        #[allow(clippy::wildcard_enum_match_arm)]
        let access = match self {
            Self::Load8Indexed => natural(Family::Load8Indexed, 1),
            Self::Load16Indexed => natural(Family::Load16Indexed, 2),
            Self::Load32Indexed => natural(Family::Load32Indexed, 4),
            Self::Load64Indexed => natural(Family::Load64Indexed, 8),
            Self::LoadIndexed {
                byte_offset,
                byte_size,
                scale,
                signed,
            } => {
                let family = match byte_size {
                    1 => Family::LoadIndexed8,
                    2 => Family::LoadIndexed16,
                    4 => Family::LoadIndexed32,
                    8 if !signed => Family::LoadIndexed64,
                    _ => return None,
                };
                IndexedMemory {
                    family,
                    byte_offset,
                    byte_size,
                    scale,
                    signed,
                }
            }
            Self::StoreIndexed {
                byte_offset,
                byte_size,
                scale,
            } if matches!(byte_size, 1 | 2 | 4 | 8) => IndexedMemory {
                family: Family::StoreIndexed,
                byte_offset,
                byte_size,
                scale,
                signed: false,
            },
            _ => return None,
        };
        matches!(access.scale, 1 | 2 | 4 | 8).then_some(access)
    }

    pub const fn call_target(self) -> Option<SelectedCallTarget> {
        // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for internal calls.
        #[allow(clippy::wildcard_enum_match_arm)]
        match self {
            Self::CallScalar { target }
            | Self::CallAggregate { target }
            | Self::CallUnit { target }
            | Self::InvokeNoNormal { target }
            | Self::TailCall { target } => Some(target),
            _ => None,
        }
    }

    pub const fn machine_callee(self) -> Option<MachineId> {
        // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for direct machine calls.
        #[allow(clippy::wildcard_enum_match_arm)]
        match self {
            Self::InvokeNoNormal {
                target: SelectedCallTarget::Machine(callee),
            }
            | Self::TailCall {
                target: SelectedCallTarget::Machine(callee),
            }
            | Self::CallScalar {
                target: SelectedCallTarget::Machine(callee),
            }
            | Self::CallAggregate {
                target: SelectedCallTarget::Machine(callee),
            }
            | Self::CallUnit {
                target: SelectedCallTarget::Machine(callee),
            } => Some(callee),
            _ => None,
        }
    }

    pub const fn call_alternative_key(self) -> MachineAlternativeKey {
        // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for call alternative families.
        #[allow(clippy::wildcard_enum_match_arm)]
        let family = match self {
            Self::InvokeNoNormal { .. } => MachineAlternativeFamily::InvokeNoNormal,
            Self::TailCall { .. } => MachineAlternativeFamily::TailCall,
            Self::CallUnit { .. } => MachineAlternativeFamily::CallUnit,
            Self::CallAggregate { .. } => MachineAlternativeFamily::CallAggregate,
            Self::NormalizedForeignCall { .. } => MachineAlternativeFamily::NormalizedForeignCall,
            _ => MachineAlternativeFamily::CallScalar,
        };
        MachineAlternativeKey { family, variant: 0 }
    }
}

#[macro_export]
macro_rules! layout_dependent_selected_transfers {
    () => {
        $crate::SelectedInstructionKind::ConditionalBranchNonZero
            | $crate::SelectedInstructionKind::ConditionalBranchZero
            | $crate::SelectedInstructionKind::BranchIfNonZeroI64
            | $crate::SelectedInstructionKind::BranchIfZeroI64
            | $crate::SelectedInstructionKind::ConditionalBranchU64LessThan
            | $crate::SelectedInstructionKind::ConditionalBranchI64LessThan
            | $crate::SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
            | $crate::SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual
            | $crate::SelectedInstructionKind::ConditionalBranchU64LessOrEqual
            | $crate::SelectedInstructionKind::ConditionalBranchU64GreaterThan
            | $crate::SelectedInstructionKind::Jump
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __selected_kind_or {
    ($( $variant:ident $({ $($fields:tt)* })? ),+ $(,)?) => {
        $( $crate::SelectedInstructionKind::$variant $({ $($fields)* })? )|+
    };
}

// An instruction's encoding path and machine semantics are separate choices.
// List each instruction once. Plain rows name the matching semantic variant.
// Projected rows spell out aliases, payloads and width-dependent semantics.
// The generated match is exhaustive, and the encoder pattern ignores payloads.
macro_rules! define_instruction_forms {
    (
        dedicated [ $( $dedicated:ident $({ $rest:tt })? ),+ $(,)? ]
        dedicated_projections [ $( $projected:ident { $($fields:tt)* } => $projection:expr, )+ ]
        general [ $( $general:ident $({ $other:tt })? $(($tuple:tt))? ),+ $(,)? ]
        general_projections [ $( $special:ident { $($operands:tt)* } => $semantic:expr, )+ ]
    ) => {
        /// Selected forms that require a dedicated encoder.
        #[macro_export]
        macro_rules! dedicated_selected_forms {
            () => {
                $crate::__selected_kind_or!(
                    $( $dedicated $({ $rest })?, )+
                    $( $projected { .. }, )+
                )
            };
        }

        /// The semantic key used alongside the instruction's register constraint
        /// to look up its machine-effect declaration.
        pub fn machine_semantic_kind(kind: SelectedInstructionKind) -> MachineSemanticKind {
            match kind {
                $( SelectedInstructionKind::$dedicated $({ $rest })? => MachineSemanticKind::$dedicated, )+
                $( SelectedInstructionKind::$projected { $($fields)* } => $projection, )+
                $( SelectedInstructionKind::$general $({ $other })? $(($tuple))? => MachineSemanticKind::$general, )+
                $( SelectedInstructionKind::$special { $($operands)* } => $semantic, )+
            }
        }
    };
}

define_instruction_forms! {
    dedicated [
        Float32ToBits, Float64ToBits, BitsToFloat32, BitsToFloat64, PackedLoadI16x4ZeroExtend,
        PackedAesEncryptRound, PackedAesEncryptLastRound, PackedAesDecryptRound,
        PackedAesDecryptLastRound, PackedSha256Message1, PackedSha256Message2,
        PackedIntegerBinary512 { .. }, PackedIntegerUnary512 { .. }, PackedInsertHigh256Of512Reg,
        PackedExtract256Of512Reg { .. }, PackedWidenU8x32ToI16x32Reg, PackedBroadcastGpr512 { .. },
        PackedAddF32x16, PackedMulF32x16, PackedUsdotAddU8I8x64ToI32x16, Vpternlogd128 { .. },
        Vpternlogd256 { .. }, Vpternlogd512 { .. }, PackedFmaF32x16, PackedSha256Rounds2,
        PackedDeinterleave3U8x16, PackedInterleave3U8x16, PackedDeinterleave4U8x16,
        PackedInterleave4U8x16, PackedInterleave4U8x8, PackedLoad128 { .. }, PackedStore128 { .. },
        PackedCmpEqU8x16, PackedMovemaskU8x16, PackedUsdotAddU8I8x16ToI32x4,
        PackedStore128Streaming { .. }, PackedLoad64ZeroExtend { .. }, PackedStore64 { .. },
        PackedLoad32ZeroExtend { .. }, PackedStore32 { .. }, PackedLoad32ZeroExtendIndexed,
        PackedLoad32ScaledIndexed { .. }, PackedStore32Indexed,
        PackedLoad64ZeroExtendIndexed { .. }, PackedLoad128Indexed { .. },
        PackedStore128Indexed { .. }, PackedLoad256Indexed { .. }, PackedStore256Indexed { .. },
        PackedStore64Indexed { .. }, PackedLoad128Pair { .. }, PackedStore128Pair { .. },
        PackedMaterializeZero, PackedFromGpr64ZeroExtend, PackedBroadcastGpr { .. },
        PackedToGpr64, PackedHighToGpr64, PackedLaneToGpr { .. }, PackedMovemaskU8x16Reg,
        PackedMovemaskU8x32Reg, PackedMovemaskU32x4Reg, PackedMovemaskU64x2Reg,
        PackedFromGpr64Pair, PackedAddI16x8Reg, PackedSubI16x8Reg,
        PackedShiftRightArithmeticI16x8Reg { .. }, PackedShuffleI16x8Reg { .. },
        PackedWidenU8x8ToI16x8Reg, PackedWidenHighU8x16ToI16x8Reg,
        PackedNarrowI16x8ToU8x8SaturatingReg, PackedAddU8x16Reg, PackedMinI16x8Reg,
        PackedCmpGtI16x8Reg, PackedBitAndI16x8Reg, PackedBitAndNotI16x8Reg, PackedAddU32x4Reg,
        PackedUdotU8x16ToU32x4Reg, PackedBitXorU64x2Reg, PackedClmulStepU64x2Reg, PackedClmulProductU64x2Reg { .. }, PackedUnaryRoundReg { .. }, PackedBinaryRoundReg { .. }, PackedTernaryRoundReg { .. },
        PackedClmulXorU64x2Reg, PackedAddF32x4Reg, ScalarFloatBinaryReg { .. },
        ScalarFloatUnaryReg { .. }, ScalarFloatCompareReg { .. }, CopyFloat64,
        ScalarFloatCompareFlags { .. }, SelectI64 { .. }, PackedSubF32x4Reg, PackedMulF32x4Reg,
        PackedFmaF32x4Reg, PackedFmaF64x2Reg, PackedTableLookup2U8x16Reg, PackedAbsDiffI16x8Reg,
        PackedDifferenceReg { .. }, PackedBitSelectI16x8Reg, PackedMulI16x8Reg, PackedTblU8x16Reg,
        PackedSanitizeTblIndicesU8x16Reg, PackedTblU8x16RawReg, PackedBitOrU8x16Reg,
        PackedCmpEqU8x16Reg, PackedCmpGtI8x16Reg, PackedBitAndU8x16Reg,
        PackedShiftLeftU32x4Reg { .. }, PackedShiftRightLogicalU32x4Reg { .. },
        PackedShiftLeftI16x8Reg { .. }, PackedShiftRightLogicalI16x8Reg { .. },
        PackedShiftLeftU64x2Reg { .. }, PackedShiftRightLogicalU64x2Reg { .. },
        PackedShiftLeftBytesU8x16Reg { .. }, PackedShiftRightBytesU8x16Reg { .. },
        PackedShuffleU32x4Reg { .. }, PackedAlignRightBytesU8x16Reg { .. }, PackedBitAndU32x4Reg,
        PackedBitAndNotU32x4Reg, PackedBitXorU32x4Reg, PackedBitOrU32x4Reg, PackedSubU8x16Reg,
        PackedMinU8x16Reg, PackedMaxU8x16Reg, PackedCmpEqU32x4Reg, PackedCmpGtI32x4Reg,
        PackedDivF32x4Reg, PackedAddF64x2Reg, PackedSubF64x2Reg, PackedMulF64x2Reg,
        PackedDivF64x2Reg, PackedMinF32x4Reg, PackedMaxF32x4Reg, PackedMinF64x2Reg,
        PackedMaxF64x2Reg, PackedNegF32x4Reg, PackedBitSelectF32x4Reg, PackedCmpEqF32x4Reg,
        PackedCmpLtF32x4Reg, PackedCmpLeF32x4Reg, PackedCmpEqF64x2Reg, PackedCmpLtF64x2Reg,
        PackedCmpLeF64x2Reg, PackedMulHighI16x8Reg, PackedMulHighRoundScaleI16x8Reg,
        PackedMulHighRoundScaleI16x8RawReg, PackedAddU64x2Reg, PackedSubU64x2Reg,
        PackedMaxI16x8Reg, PackedCmpEqI16x8Reg, PackedSaturatingAddU8x16Reg,
        PackedSaturatingSubU8x16Reg, PackedSaturatingAddI8x16Reg, PackedSaturatingSubI8x16Reg,
        PackedSaturatingAddI16x8Reg, PackedSaturatingSubI16x8Reg, PackedSaturatingAddU16x8Reg,
        PackedSaturatingSubU16x8Reg, PackedMinI8x16Reg, PackedMaxI8x16Reg, PackedMinU16x8Reg,
        PackedMaxU16x8Reg, PackedMinI32x4Reg, PackedMaxI32x4Reg, PackedMinU32x4Reg,
        PackedMaxU32x4Reg, PackedAvgU8x16Reg, PackedAvgU16x8Reg, PackedMulHighU16x8Reg,
        PackedMulAddWordsToI32x4Reg, PackedMulAddBytesU8I8SatToI16x8Reg, PackedCmpEqU64x2Reg,
        PackedCmpGtI64x2Reg, PackedMulI32x4Reg, PackedShiftRightArithmeticI32x4Reg { .. },
        PackedWidenI16x4ToI32x4Reg, PackedNarrowI32x4ToI16x4SaturatingReg,
        PackedNarrowI32x4ToI16x4WrappingReg, PackedSubI32x4Reg,
        PackedPackI32x4PairToI16x8SaturatingReg, PackedNarrowPairI16x8ToU8x16SaturatingReg,
        PackedWidenDupU8x4ToI16x8Reg, PackedRoundingShiftRightArithmeticI32x4Reg { .. },
        PackedWidenLowI16x8ToI32x4Reg, PackedWidenHighI16x8ToI32x4Reg, PackedAbsI16x8Reg,
        PackedAbsI8x16Reg, PackedAbsI32x4Reg, PackedSqrtF32x4Reg, PackedSqrtF64x2Reg,
        PackedConvertI32x4ToF32x4Reg, PackedConvertF16x4ToF32x4Reg, PackedConvertF32x4ToF16x4Reg,
        PackedConvertF32x4ToI32x4SaturatingReg, PackedMulAddI32x4Reg, PackedMulSubI32x4Reg,
        PackedMulAddI16x8Reg, PackedMulSubI16x8Reg,
        PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. },
        PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. },
        PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { .. },
        PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }, PackedCopy128Reg,
        Float64ToVector128, Vector128ToFloat64, MaterializeScalarFloatImmediate { .. },
        VZeroUpper, PackedLoad512 { .. }, PackedLoad256 { .. }, PackedStore512 { .. },
        PackedStore256 { .. }, PackedMaterializeZero256, PackedMaterializeZero512,
        PackedBroadcastGpr256 { .. }, PackedBroadcastLoad64To256 { .. },
        PackedBroadcastLoad128To256 { .. }, PackedCopy512Reg, PackedCopy256Reg,
        PackedSplatF32x8Reg, PackedAddF32x8Reg, PackedSubF32x8Reg, PackedMulF32x8Reg,
        PackedFmaF32x8Reg, PackedSdotAddI8x32ToI32x8Reg { .. }, PackedUsdotAddU8I8x32ToI32x8Reg,
        PackedAvxVnniDotAddU8I8x32Reg { .. }, PackedConvertF16x8ToF32x8Reg,
        PackedConvertF32x8ToF16x8Reg, PackedHsumF32x8ToF32Reg, PackedAddI16x16Reg,
        PackedSubI16x16Reg, PackedMaddI16x16ToI32x8Reg, PackedAddI32x8Reg, PackedSubI32x8Reg,
        PackedMulI32x8Reg, PackedPackI32x8ToI16x16Reg, PackedNarrowI16x16ToU8x32Reg,
        PackedSraI16x16Reg { .. }, PackedSraI32x8Reg { .. }, PackedSllI32x8Reg { .. },
        PackedMinI32x8Reg, PackedMaxI32x8Reg, PackedSrlI32x8Reg { .. }, PackedPermuteVarI32x8Reg,
        PackedMinI16x16Reg, PackedMaxI16x16Reg, PackedSllI16x16Reg { .. },
        PackedSrlI16x16Reg { .. }, PackedMinF32x8Reg, PackedMaxF32x8Reg,
        PackedConvertF32x8ToI32x8SaturatingReg, PackedConvertI32x8ToF32x8Reg,
        PackedCmpGtI16x16Reg, PackedCmpF32x8Reg { .. }, PackedAndNotU8x32Reg,
        PackedAbsDiffI16x16Reg, PackedWidenU8x16ToI16x16Reg, PackedWidenI16x8ToI32x8Reg,
        PackedAddU8x32Reg, PackedSubU8x32Reg, PackedSaturatingAddU8x32Reg,
        PackedSaturatingSubU8x32Reg, PackedSaturatingAddI16x16Reg, PackedSaturatingSubI16x16Reg,
        PackedXorU8x32Reg, PackedAndU8x32Reg, PackedOrU8x32Reg, PackedSaturatingAddI8x32Reg,
        PackedSaturatingAddU16x16Reg, PackedSaturatingSubU16x16Reg, PackedCmpEqI16x16Reg,
        PackedAddI64x4Reg, PackedSubI64x4Reg, PackedCmpEqI64x4Reg, PackedCmpGtI64x4Reg,
        PackedSaturatingSubI8x32Reg, PackedMinI8x32Reg, PackedMaxI8x32Reg, PackedCmpGtI8x32Reg,
        PackedMinU8x32Reg, PackedShuffleBytesU8x32Reg, PackedMaxU8x32Reg, PackedEqualU8x32Reg,
        PackedUnpackLowWordsI16x16Reg, PackedUnpackHighWordsI16x16Reg,
        PackedPackInLanesI32x8ToI16x16Reg, PackedUnpackLowDoublewordsI16x16Reg,
        PackedUnpackHighDoublewordsI16x16Reg, PackedUnpackLowQuadwordsI16x16Reg,
        PackedUnpackHighQuadwordsI16x16Reg, PackedNarrowPairInLanesI16x16ToU8x32Reg,
        PackedBlendHalvesI256Reg, PackedInsertHigh128Of256Reg, PackedExtractLow128Of256Reg,
        PackedExtractHigh128Of256Reg, PackedWidenLowInLanesU8x32Reg,
        PackedWidenHighInLanesU8x32Reg, PackedMulI16x16Reg, PackedMulHighI16x16Reg,
        PackedMulHighRoundScaleI16x16Reg, PackedMulHighRoundScaleI16x16RawReg,
        PackedMulAddBytesU8I8SatToI16x16Reg, PackedAlignRightBytesU8x32Reg { .. },
        PackedPermute2x128I16x16Reg { .. }, PackedWidenU8x8ToI32x8Reg,
        PackedUnpackLowBytesU8x32Reg, PackedUnpackHighBytesU8x32Reg, PackedUnpackLowBytesU8x16Reg,
        PackedUnpackHighBytesU8x16Reg, PackedConcatU8x8Reg, PackedWidenAddU8x8ToI16x8Reg,
        PackedWidenAddHighU8x16ToI16x8Reg, PackedWidenMulU8x8ToU16x8Reg,
        PackedWidenMulHighU8x16ToU16x8Reg, PackedWidenMulAddU8x8ToU16x8Reg,
        PackedWidenMulAddHighU8x16ToU16x8Reg, PackedWidenMulI16x4ToI32x4Reg,
        PackedWidenMulHighI16x8ToI32x4Reg, PackedWidenMulAddI16x4ToI32x4Reg,
        PackedWidenMulAddHighI16x8ToI32x4Reg, PackedWidenMulI32x2ToI64x2Reg,
        PackedWidenMulHighI32x4ToI64x2Reg, PackedWidenMulU32x2ToU64x2Reg,
        PackedWidenMulHighU32x4ToU64x2Reg, PackedWidenMulAddI32x2ToI64x2Reg,
        PackedWidenMulAddHighI32x4ToI64x2Reg, PackedWidenMulAddU32x2ToU64x2Reg,
        PackedWidenMulAddHighU32x4ToU64x2Reg, PackedUdotAddU8x16ToU32x4Reg,
        PackedSdotAddI8x16ToI32x4Reg, PackedUsdotAddU8I8x16ToI32x4Reg,
        PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. },
        PackedCmpGeU16x8Reg, PackedCmpGtU16x8Reg, PackedSubHalvingU16x8Reg,
        PackedShiftLanesI16x8Reg, PackedShiftLanesU16x8Reg, PackedShiftLeftUniformI16x8Reg,
        PackedVexShiftLeftUniformI16x8Reg, PackedSseBinary128Reg { .. },
        PackedSseUnary128Reg { .. }, PackedSseMaterializeZero, PackedSadU8x32Reg,
        PackedAbsI8x32Reg, PackedAbsI16x16Reg, PackedAbsI32x8Reg, PackedMinU16x16Reg,
        PackedMaxU16x16Reg, PackedMinU32x8Reg, PackedMaxU32x8Reg,
        PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }, PackedAbsF32x4Reg,
        PackedAbsF64x2Reg, PackedNegF64x2Reg, PackedReduceIntReg { .. },
        PackedReduceFloatReg { .. }, PackedShuffleGeneralI16x8Reg { .. },
        PackedDeinterleave3U8x16MemToRegs, PackedInterleave3U8x16RegsToMem,
        PackedDeinterleave4U8x16MemToRegs, PackedInterleave4U8x16RegsToMem,
        PackedInterleave4U8x8RegsToMem, CopyBytes, VectorCopyBytes, StreamingCopy, ZeroBytes,
        VectorZeroBytes, ScanByteSequence { .. }, LoadEncodedScalar, StoreEncodedScalar,
        CompareByteSequences, Load8Indexed, Load16Indexed, Load32Indexed, Load64Indexed,
        StoreIndexed { .. }, CompareMemI64 { .. }, AddMemI64 { .. }, Load8 { .. }, Load16 { .. },
        Load32 { .. }, Load64 { .. }, Load64Pair { .. }, Store64Pair { .. }, StorePacked { .. },
        Store { .. }, AddressOffset { .. }, Store64 { .. }, Load8Frame { .. }, Load16Frame { .. },
        Load32Frame { .. }, Load64Frame { .. }, Store8Frame { .. }, Store16Frame { .. },
        Store32Frame { .. }, PackedLoad256Frame { .. }, PackedLoad512Frame { .. },
        PackedLoad128Frame { .. }, PackedStore256Frame { .. }, PackedStore512Frame { .. },
        PackedStore128Frame { .. }, PackedLoad128FramePair { .. }, PackedStore128FramePair { .. },
        LoadFloat64Frame { .. }, StoreFloat64Frame { .. }, HostedExitProcessI32,
        SaveFloatingControl { .. }, RestoreFloatingControl { .. }, HostedWriteByteI32 { .. },
        FrameAddress { .. }, InvokeNoNormal { .. }, TailCall { .. }, CallUnit { .. },
        CallAggregate { .. }, NormalizedForeignCall { .. }, CallScalar { .. },
    ]
    dedicated_projections [
        AccessorScalarAccess { form, .. } => MachineSemanticKind::AccessorScalarAccess(form),
        SelectTransformedI64 { .. } => MachineSemanticKind::SelectI64,
        PackedVexShiftLeftU32x4Reg { .. } => MachineSemanticKind::PackedShiftLeftU32x4Reg,
        PackedVexShiftRightArithmeticI32x4Reg { .. } => MachineSemanticKind::PackedShiftRightArithmeticI32x4Reg,
        PackedLoadInteger512 { .. } => MachineSemanticKind::PackedLoad512,
        PackedStoreInteger512 { .. } => MachineSemanticKind::PackedStore512,
        LoadPacked { width, .. } => match width {
            PackedByteWidth::Three => MachineSemanticKind::LoadPacked3,
            PackedByteWidth::Five => MachineSemanticKind::LoadPacked5,
            PackedByteWidth::Six => MachineSemanticKind::LoadPacked6,
            PackedByteWidth::Seven => MachineSemanticKind::LoadPacked7,
        },
        LoadIndexed { byte_size, .. } => match byte_size {
            1 => MachineSemanticKind::LoadIndexed8,
            2 => MachineSemanticKind::LoadIndexed16,
            4 => MachineSemanticKind::LoadIndexed32,
            _ => MachineSemanticKind::LoadIndexed64,
        },
        CompareMemI64Immediate { byte_size, .. } => {
            if byte_size == 1 {
                MachineSemanticKind::CompareMemByteImmediate
            } else {
                MachineSemanticKind::CompareMemI64Immediate
            }
        },
    ]
    general [
        InstalledInterruptCpuCheck { .. }, InstalledInterruptTaskCommit { .. },
        InstalledInterruptTablePublication { .. }, PortWrite { .. }, AtomicFence, Crash,
        PrivilegedCrash, ByteViewAddress, AddShiftedLeftI64 { .. }, MultiplyAddI64,
        ShiftedAluI64 { .. }, ShiftedAluI32 { .. }, ImageAddress { .. }, CompareI64Zero,
        CompareI64, CompareShiftedI64 { .. }, CompareShiftedI32 { .. }, TestShiftedI64 { .. },
        TestShiftedI32 { .. }, CompareI64Immediate { .. }, ConditionalCompareI64 { .. },
        ConditionalCompareI64Immediate { .. }, MaterializeI64 { .. }, ExactDivideU64 { .. },
        ExactRemainderU64 { .. }, WrappingRemainderI64 { .. }, WrappingDivideI64 { .. },
        ExactDivideI64 { .. }, ExactRemainderI64 { .. }, MultiplyHighU64, MultiplyHighI64,
        WrappingAddI64, WrappingSubtractI64, WrappingMultiplyI64, CopyI64, Bmi1AndnI64,
        Bmi1BlsrI64, Bmi2BzhiU64, BitwiseAndI64, BitwiseOrI64, BitwiseXorI64, BitwiseNotI64,
        LzcntU64, LzcntU32, LeadingZerosNonZeroU64, LeadingZerosNonZeroU32,
        TrailingZerosNonZeroU64, TrailingZerosNonZeroU32,
        Bmi1TrailingZerosU64, Bmi1TrailingZerosU32, TrailingZerosU64, TrailingZerosU32,
        LeadingZerosU64, LeadingZerosU32, SwapBytesU64, SwapBytesU32, CountOnesU64, CountOnesU32,
        Sse42CountOnesU64, Sse42CountOnesU32, WrappingShiftLeftI64, WrappingShiftRightI64,
        WrappingShiftRightU64, Bmi2WrappingShiftI64 { .. }, Bmi2ExactShiftI64 { .. },
        ExactShiftLeftI64 { .. }, ExactShiftRightI64 { .. }, ExactShiftRightU64 { .. },
        ZeroExtendU8, ZeroExtendU32, ZeroExtendU16, ExtendIntegerWord(_), SignExtendI8,
        SignExtendI16, SignExtendI32, ExactAddI64 { .. }, ExactSubtractI64 { .. },
        ExactMultiplyI64 { .. }, ExactAddI64Immediate { .. }, ExactMultiplyI64Immediate { .. },
        WrappingMultiplyI64Immediate { .. }, ExactSubtractI64Immediate { .. },
        WrappingSubtractI64Immediate { .. }, ShiftLeftI64Immediate { .. },
        ShiftRightU64Immediate { .. }, ShiftRightI64Immediate { .. },
        RotateRightI64Immediate { .. }, RotateRightI32Immediate { .. }, BitwiseAndI64Mask { .. },
        ExtractBitsU64 { .. }, WrappingAddI64Immediate { .. }, BitwiseAndI64Immediate { .. },
        BitwiseOrI64Immediate { .. }, BitwiseXorI64Immediate { .. }, ConditionalBranchNonZero,
        ConditionalBranchZero, BranchIfNonZeroI64, BranchIfZeroI64, ConditionalBranchU64LessThan,
        ConditionalBranchI64LessThan, ConditionalBranchU64GreaterOrEqual,
        ConditionalBranchI64GreaterOrEqual, ConditionalBranchU64LessOrEqual,
        ConditionalBranchU64GreaterThan, Jump, ReturnScalar, ReturnAggregate { .. }, ReturnUnit,
        MaterializeBooleanEqual, MaterializeBooleanNotEqual, MaterializeBooleanU64LessThan,
        MaterializeBooleanI64LessThan, MaterializeBooleanU64LessOrEqual,
        MaterializeBooleanI64LessOrEqual,
    ]
    general_projections [
        RegisterAccess { operation } => register_semantic_kind(operation),
        AtomicAccess { form } => MachineSemanticKind::AtomicAccess(form),
        NearestIeeeFloatArithmetic { form } => MachineSemanticKind::NearestIeeeFloatArithmetic(form),
        FloatResultPolicy { form } => MachineSemanticKind::FloatResultPolicy(form),
        SaturatingAdd { carrier } => MachineSemanticKind::SaturatingAdd(carrier),
        SaturatingSubtract { carrier } => MachineSemanticKind::SaturatingSubtract(carrier),
        SaturatingDivide { carrier, .. } => MachineSemanticKind::SaturatingDivide(carrier),
        SaturatingRemainder { carrier, .. } => MachineSemanticKind::SaturatingRemainder(carrier),
        SaturatingMultiply { carrier } => MachineSemanticKind::SaturatingMultiply(carrier),
        TrappingInteger { form } => MachineSemanticKind::TrappingInteger(form),
    ]
}

fn register_semantic_kind(operation: crate::RegisterOperation) -> MachineSemanticKind {
    use crate::{
        FxStateOperation, GlobalDescriptorTableOperation, PrivilegeExitKind, RegisterOperation,
        SegmentReload, SystemRegister,
    };

    match operation {
        RegisterOperation::TaskRegisterActivate => MachineSemanticKind::TaskRegisterActivate,
        RegisterOperation::SegmentReload(SegmentReload::Code) => {
            MachineSemanticKind::CodeSegmentReload
        }
        RegisterOperation::SegmentReload(SegmentReload::Data) => {
            MachineSemanticKind::DataSegmentReload
        }
        RegisterOperation::SegmentRead(_) => MachineSemanticKind::SegmentSelectorRead,
        RegisterOperation::TaskRegisterRead => MachineSemanticKind::TaskRegisterRead,
        RegisterOperation::GlobalDescriptorTable(GlobalDescriptorTableOperation::Store) => {
            MachineSemanticKind::GlobalDescriptorTableStore
        }
        RegisterOperation::GlobalDescriptorTable(GlobalDescriptorTableOperation::Load) => {
            MachineSemanticKind::GlobalDescriptorTableLoad
        }
        RegisterOperation::FxState(FxStateOperation::Save) => MachineSemanticKind::FxStateSave,
        RegisterOperation::FxState(FxStateOperation::Restore) => {
            MachineSemanticKind::FxStateRestore
        }
        RegisterOperation::PrivilegeExit(PrivilegeExitKind::InterruptReturn) => {
            MachineSemanticKind::PrivilegeInterruptReturn
        }
        RegisterOperation::PrivilegeExit(PrivilegeExitKind::InterruptReturnFullContext) => {
            MachineSemanticKind::PrivilegeInterruptReturnFullContext
        }
        RegisterOperation::PrivilegeExit(PrivilegeExitKind::SystemReturn) => {
            MachineSemanticKind::PrivilegeSystemReturn
        }
        RegisterOperation::PrivilegeExit(PrivilegeExitKind::SystemReturnFullContext) => {
            MachineSemanticKind::PrivilegeSystemReturnFullContext
        }
        RegisterOperation::SystemRead(SystemRegister::Control(_)) => {
            MachineSemanticKind::ControlRegisterRead
        }
        RegisterOperation::SystemWrite(SystemRegister::Control(_)) => {
            MachineSemanticKind::ControlRegisterWrite
        }
        RegisterOperation::SystemRead(_) | RegisterOperation::Aarch64ReadDit => {
            MachineSemanticKind::SystemRegisterRead
        }
        RegisterOperation::SystemWrite(_) | RegisterOperation::Aarch64RestoreDit => {
            MachineSemanticKind::SystemRegisterWrite
        }
        RegisterOperation::PortRead
        | RegisterOperation::PortRead16
        | RegisterOperation::PortRead32 => MachineSemanticKind::PortRegisterRead,
        RegisterOperation::PortWrite
        | RegisterOperation::PortWrite16
        | RegisterOperation::PortWrite32 => MachineSemanticKind::PortRegisterWrite,
        RegisterOperation::ModelSpecificRead => MachineSemanticKind::ModelSpecificRead,
        RegisterOperation::ModelSpecificWrite | RegisterOperation::ModelSpecificEntryWrite => {
            MachineSemanticKind::ModelSpecificWrite
        }
        RegisterOperation::CpuFeatureProbe(_) => MachineSemanticKind::CpuFeatureProbe,
        RegisterOperation::TimeStampCounterRead => MachineSemanticKind::TimeStampCounterRead,
        RegisterOperation::PrefetchRead { .. } => MachineSemanticKind::PrefetchRead,
        RegisterOperation::CpuPause => MachineSemanticKind::CpuPause,
        RegisterOperation::CpuNop => MachineSemanticKind::CpuNop,
        RegisterOperation::ProcessorHalt => MachineSemanticKind::ProcessorHalt,
        RegisterOperation::SwapGsBase => MachineSemanticKind::SwapGsBase,
        RegisterOperation::SoftwareInterrupt(_) => MachineSemanticKind::SoftwareInterrupt,
        RegisterOperation::MemoryFence(_)
        | RegisterOperation::Aarch64EnableDit
        | RegisterOperation::Aarch64SpeculationBarrier => MachineSemanticKind::MemoryFence,
        RegisterOperation::InterruptControl(_) => MachineSemanticKind::InterruptControl,
    }
}

/// Closed instruction families for passes that handle only part of the ISA.
/// Each list is explicit so extending the enum breaks incomplete matches.
#[macro_export]
macro_rules! selected_instruction_family {
    (packed_memory) => {
        $crate::SelectedInstructionKind::PackedLoadI16x4ZeroExtend
            | $crate::SelectedInstructionKind::PackedLoad128 { .. }
            | $crate::SelectedInstructionKind::PackedStore128 { .. }
            | $crate::SelectedInstructionKind::PackedStore128Streaming { .. }
            | $crate::SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
            | $crate::SelectedInstructionKind::PackedStore64 { .. }
            | $crate::SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
            | $crate::SelectedInstructionKind::PackedStore32 { .. }
            | $crate::SelectedInstructionKind::PackedLoad32ZeroExtendIndexed
            | $crate::SelectedInstructionKind::PackedLoad32ScaledIndexed { .. }
            | $crate::SelectedInstructionKind::PackedStore32Indexed
            | $crate::SelectedInstructionKind::PackedLoad64ZeroExtendIndexed { .. }
            | $crate::SelectedInstructionKind::PackedLoad128Indexed { .. }
            | $crate::SelectedInstructionKind::PackedStore128Indexed { .. }
            | $crate::SelectedInstructionKind::PackedLoad256Indexed { .. }
            | $crate::SelectedInstructionKind::PackedStore256Indexed { .. }
            | $crate::SelectedInstructionKind::PackedStore64Indexed { .. }
            | $crate::SelectedInstructionKind::PackedLoad128Pair { .. }
            | $crate::SelectedInstructionKind::PackedStore128Pair { .. }
            | $crate::SelectedInstructionKind::PackedLoadInteger512 { .. }
            | $crate::SelectedInstructionKind::PackedStoreInteger512 { .. }
            | $crate::SelectedInstructionKind::PackedLoad512 { .. }
            | $crate::SelectedInstructionKind::PackedLoad256 { .. }
            | $crate::SelectedInstructionKind::PackedStore512 { .. }
            | $crate::SelectedInstructionKind::PackedStore256 { .. }
            | $crate::SelectedInstructionKind::PackedLoad256Frame { .. }
            | $crate::SelectedInstructionKind::PackedLoad512Frame { .. }
            | $crate::SelectedInstructionKind::PackedLoad128Frame { .. }
            | $crate::SelectedInstructionKind::PackedStore256Frame { .. }
            | $crate::SelectedInstructionKind::PackedStore512Frame { .. }
            | $crate::SelectedInstructionKind::PackedStore128Frame { .. }
            | $crate::SelectedInstructionKind::PackedLoad128FramePair { .. }
            | $crate::SelectedInstructionKind::PackedStore128FramePair { .. }
    };
    (packed_float) => {
        $crate::SelectedInstructionKind::PackedAddF32x16
            | $crate::SelectedInstructionKind::PackedMulF32x16
            | $crate::SelectedInstructionKind::PackedFmaF32x16
            | $crate::SelectedInstructionKind::PackedAddF32x4Reg
            | $crate::SelectedInstructionKind::PackedSubF32x4Reg
            | $crate::SelectedInstructionKind::PackedMulF32x4Reg
            | $crate::SelectedInstructionKind::PackedFmaF32x4Reg
            | $crate::SelectedInstructionKind::PackedFmaF64x2Reg
            | $crate::SelectedInstructionKind::PackedDivF32x4Reg
            | $crate::SelectedInstructionKind::PackedAddF64x2Reg
            | $crate::SelectedInstructionKind::PackedSubF64x2Reg
            | $crate::SelectedInstructionKind::PackedMulF64x2Reg
            | $crate::SelectedInstructionKind::PackedDivF64x2Reg
            | $crate::SelectedInstructionKind::PackedMinF32x4Reg
            | $crate::SelectedInstructionKind::PackedMaxF32x4Reg
            | $crate::SelectedInstructionKind::PackedMinF64x2Reg
            | $crate::SelectedInstructionKind::PackedMaxF64x2Reg
            | $crate::SelectedInstructionKind::PackedNegF32x4Reg
            | $crate::SelectedInstructionKind::PackedBitSelectF32x4Reg
            | $crate::SelectedInstructionKind::PackedCmpEqF32x4Reg
            | $crate::SelectedInstructionKind::PackedCmpLtF32x4Reg
            | $crate::SelectedInstructionKind::PackedCmpLeF32x4Reg
            | $crate::SelectedInstructionKind::PackedCmpEqF64x2Reg
            | $crate::SelectedInstructionKind::PackedCmpLtF64x2Reg
            | $crate::SelectedInstructionKind::PackedCmpLeF64x2Reg
            | $crate::SelectedInstructionKind::PackedSqrtF32x4Reg
            | $crate::SelectedInstructionKind::PackedSqrtF64x2Reg
            | $crate::SelectedInstructionKind::PackedConvertI32x4ToF32x4Reg
            | $crate::SelectedInstructionKind::PackedConvertF16x4ToF32x4Reg
            | $crate::SelectedInstructionKind::PackedConvertF32x4ToF16x4Reg
            | $crate::SelectedInstructionKind::PackedConvertF32x4ToI32x4SaturatingReg
            | $crate::SelectedInstructionKind::PackedSplatF32x8Reg
            | $crate::SelectedInstructionKind::PackedAddF32x8Reg
            | $crate::SelectedInstructionKind::PackedSubF32x8Reg
            | $crate::SelectedInstructionKind::PackedMulF32x8Reg
            | $crate::SelectedInstructionKind::PackedFmaF32x8Reg
            | $crate::SelectedInstructionKind::PackedConvertF16x8ToF32x8Reg
            | $crate::SelectedInstructionKind::PackedConvertF32x8ToF16x8Reg
            | $crate::SelectedInstructionKind::PackedHsumF32x8ToF32Reg
            | $crate::SelectedInstructionKind::PackedMinF32x8Reg
            | $crate::SelectedInstructionKind::PackedMaxF32x8Reg
            | $crate::SelectedInstructionKind::PackedConvertF32x8ToI32x8SaturatingReg
            | $crate::SelectedInstructionKind::PackedConvertI32x8ToF32x8Reg
            | $crate::SelectedInstructionKind::PackedCmpF32x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedAbsF32x4Reg
            | $crate::SelectedInstructionKind::PackedAbsF64x2Reg
            | $crate::SelectedInstructionKind::PackedNegF64x2Reg
    };
    (packed_integer_arithmetic) => {
        $crate::SelectedInstructionKind::PackedCmpEqU8x16
            | $crate::SelectedInstructionKind::PackedAddI16x8Reg
            | $crate::SelectedInstructionKind::PackedSubI16x8Reg
            | $crate::SelectedInstructionKind::PackedAddU8x16Reg
            | $crate::SelectedInstructionKind::PackedMinI16x8Reg
            | $crate::SelectedInstructionKind::PackedCmpGtI16x8Reg
            | $crate::SelectedInstructionKind::PackedAddU32x4Reg
            | $crate::SelectedInstructionKind::PackedAbsDiffI16x8Reg
            | $crate::SelectedInstructionKind::PackedMulI16x8Reg
            | $crate::SelectedInstructionKind::PackedMulI32x4Reg
            | $crate::SelectedInstructionKind::PackedSubI32x4Reg
            | $crate::SelectedInstructionKind::PackedCmpEqU8x16Reg
            | $crate::SelectedInstructionKind::PackedCmpGtI8x16Reg
            | $crate::SelectedInstructionKind::PackedSubU8x16Reg
            | $crate::SelectedInstructionKind::PackedMinU8x16Reg
            | $crate::SelectedInstructionKind::PackedMaxU8x16Reg
            | $crate::SelectedInstructionKind::PackedCmpEqU32x4Reg
            | $crate::SelectedInstructionKind::PackedCmpGtI32x4Reg
            | $crate::SelectedInstructionKind::PackedMulHighI16x8Reg
            | $crate::SelectedInstructionKind::PackedMulHighRoundScaleI16x8Reg
            | $crate::SelectedInstructionKind::PackedMulHighRoundScaleI16x8RawReg
            | $crate::SelectedInstructionKind::PackedAddU64x2Reg
            | $crate::SelectedInstructionKind::PackedSubU64x2Reg
            | $crate::SelectedInstructionKind::PackedMaxI16x8Reg
            | $crate::SelectedInstructionKind::PackedCmpEqI16x8Reg
            | $crate::SelectedInstructionKind::PackedSaturatingAddU8x16Reg
            | $crate::SelectedInstructionKind::PackedSaturatingSubU8x16Reg
            | $crate::SelectedInstructionKind::PackedSaturatingAddI8x16Reg
            | $crate::SelectedInstructionKind::PackedSaturatingSubI8x16Reg
            | $crate::SelectedInstructionKind::PackedSaturatingAddI16x8Reg
            | $crate::SelectedInstructionKind::PackedSaturatingSubI16x8Reg
            | $crate::SelectedInstructionKind::PackedSaturatingAddU16x8Reg
            | $crate::SelectedInstructionKind::PackedSaturatingSubU16x8Reg
            | $crate::SelectedInstructionKind::PackedMinI8x16Reg
            | $crate::SelectedInstructionKind::PackedMaxI8x16Reg
            | $crate::SelectedInstructionKind::PackedMinU16x8Reg
            | $crate::SelectedInstructionKind::PackedMaxU16x8Reg
            | $crate::SelectedInstructionKind::PackedMinI32x4Reg
            | $crate::SelectedInstructionKind::PackedMaxI32x4Reg
            | $crate::SelectedInstructionKind::PackedMinU32x4Reg
            | $crate::SelectedInstructionKind::PackedMaxU32x4Reg
            | $crate::SelectedInstructionKind::PackedAvgU8x16Reg
            | $crate::SelectedInstructionKind::PackedAvgU16x8Reg
            | $crate::SelectedInstructionKind::PackedMulHighU16x8Reg
            | $crate::SelectedInstructionKind::PackedMulAddWordsToI32x4Reg
            | $crate::SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8Reg
            | $crate::SelectedInstructionKind::PackedCmpEqU64x2Reg
            | $crate::SelectedInstructionKind::PackedCmpGtI64x2Reg
            | $crate::SelectedInstructionKind::PackedAbsI16x8Reg
            | $crate::SelectedInstructionKind::PackedAbsI8x16Reg
            | $crate::SelectedInstructionKind::PackedAbsI32x4Reg
            | $crate::SelectedInstructionKind::PackedMulAddI32x4Reg
            | $crate::SelectedInstructionKind::PackedMulSubI32x4Reg
            | $crate::SelectedInstructionKind::PackedMulAddI16x8Reg
            | $crate::SelectedInstructionKind::PackedMulSubI16x8Reg
            | $crate::SelectedInstructionKind::PackedAddI16x16Reg
            | $crate::SelectedInstructionKind::PackedSubI16x16Reg
            | $crate::SelectedInstructionKind::PackedMaddI16x16ToI32x8Reg
            | $crate::SelectedInstructionKind::PackedAddI32x8Reg
            | $crate::SelectedInstructionKind::PackedSubI32x8Reg
            | $crate::SelectedInstructionKind::PackedMulI32x8Reg
            | $crate::SelectedInstructionKind::PackedMinI32x8Reg
            | $crate::SelectedInstructionKind::PackedMaxI32x8Reg
            | $crate::SelectedInstructionKind::PackedMinI16x16Reg
            | $crate::SelectedInstructionKind::PackedMaxI16x16Reg
            | $crate::SelectedInstructionKind::PackedCmpGtI16x16Reg
            | $crate::SelectedInstructionKind::PackedAbsDiffI16x16Reg
            | $crate::SelectedInstructionKind::PackedAddU8x32Reg
            | $crate::SelectedInstructionKind::PackedSubU8x32Reg
            | $crate::SelectedInstructionKind::PackedSaturatingAddU8x32Reg
            | $crate::SelectedInstructionKind::PackedSaturatingSubU8x32Reg
            | $crate::SelectedInstructionKind::PackedSaturatingAddI16x16Reg
            | $crate::SelectedInstructionKind::PackedSaturatingSubI16x16Reg
            | $crate::SelectedInstructionKind::PackedSaturatingAddI8x32Reg
            | $crate::SelectedInstructionKind::PackedSaturatingAddU16x16Reg
            | $crate::SelectedInstructionKind::PackedSaturatingSubU16x16Reg
            | $crate::SelectedInstructionKind::PackedCmpEqI16x16Reg
            | $crate::SelectedInstructionKind::PackedAddI64x4Reg
            | $crate::SelectedInstructionKind::PackedSubI64x4Reg
            | $crate::SelectedInstructionKind::PackedCmpEqI64x4Reg
            | $crate::SelectedInstructionKind::PackedCmpGtI64x4Reg
            | $crate::SelectedInstructionKind::PackedSaturatingSubI8x32Reg
            | $crate::SelectedInstructionKind::PackedMinI8x32Reg
            | $crate::SelectedInstructionKind::PackedMaxI8x32Reg
            | $crate::SelectedInstructionKind::PackedCmpGtI8x32Reg
            | $crate::SelectedInstructionKind::PackedMinU8x32Reg
            | $crate::SelectedInstructionKind::PackedMaxU8x32Reg
            | $crate::SelectedInstructionKind::PackedMulI16x16Reg
            | $crate::SelectedInstructionKind::PackedMulHighI16x16Reg
            | $crate::SelectedInstructionKind::PackedMulHighRoundScaleI16x16Reg
            | $crate::SelectedInstructionKind::PackedMulHighRoundScaleI16x16RawReg
            | $crate::SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x16Reg
            | $crate::SelectedInstructionKind::PackedCmpGeU16x8Reg
            | $crate::SelectedInstructionKind::PackedCmpGtU16x8Reg
            | $crate::SelectedInstructionKind::PackedSubHalvingU16x8Reg
            | $crate::SelectedInstructionKind::PackedAbsI8x32Reg
            | $crate::SelectedInstructionKind::PackedAbsI16x16Reg
            | $crate::SelectedInstructionKind::PackedAbsI32x8Reg
            | $crate::SelectedInstructionKind::PackedMinU16x16Reg
            | $crate::SelectedInstructionKind::PackedMaxU16x16Reg
            | $crate::SelectedInstructionKind::PackedMinU32x8Reg
            | $crate::SelectedInstructionKind::PackedMaxU32x8Reg
    };
    (packed_shifts) => {
        $crate::SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { .. }
            | $crate::SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
            | $crate::SelectedInstructionKind::PackedVexShiftLeftU32x4Reg { .. }
            | $crate::SelectedInstructionKind::PackedVexShiftRightArithmeticI32x4Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftLeftU32x4Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftRightLogicalU32x4Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftLeftI16x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftRightLogicalI16x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftLeftU64x2Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftRightLogicalU64x2Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftLeftBytesU8x16Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftRightBytesU8x16Reg { .. }
            | $crate::SelectedInstructionKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. }
            | $crate::SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { .. }
            | $crate::SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | $crate::SelectedInstructionKind::PackedSraI16x16Reg { .. }
            | $crate::SelectedInstructionKind::PackedSraI32x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedSllI32x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedSrlI32x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedSllI16x16Reg { .. }
            | $crate::SelectedInstructionKind::PackedSrlI16x16Reg { .. }
            | $crate::SelectedInstructionKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
            | $crate::SelectedInstructionKind::PackedShiftLanesI16x8Reg
            | $crate::SelectedInstructionKind::PackedShiftLanesU16x8Reg
            | $crate::SelectedInstructionKind::PackedShiftLeftUniformI16x8Reg
            | $crate::SelectedInstructionKind::PackedVexShiftLeftUniformI16x8Reg
            | $crate::SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
    };
    (packed_width_changes) => {
        $crate::SelectedInstructionKind::PackedWidenU8x32ToI16x32Reg
            | $crate::SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg
            | $crate::SelectedInstructionKind::PackedWidenHighU8x16ToI16x8Reg
            | $crate::SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg
            | $crate::SelectedInstructionKind::PackedWidenI16x4ToI32x4Reg
            | $crate::SelectedInstructionKind::PackedNarrowI32x4ToI16x4SaturatingReg
            | $crate::SelectedInstructionKind::PackedNarrowI32x4ToI16x4WrappingReg
            | $crate::SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg
            | $crate::SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
            | $crate::SelectedInstructionKind::PackedWidenDupU8x4ToI16x8Reg
            | $crate::SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg
            | $crate::SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg
            | $crate::SelectedInstructionKind::PackedPackI32x8ToI16x16Reg
            | $crate::SelectedInstructionKind::PackedNarrowI16x16ToU8x32Reg
            | $crate::SelectedInstructionKind::PackedWidenU8x16ToI16x16Reg
            | $crate::SelectedInstructionKind::PackedWidenI16x8ToI32x8Reg
            | $crate::SelectedInstructionKind::PackedUnpackLowWordsI16x16Reg
            | $crate::SelectedInstructionKind::PackedUnpackHighWordsI16x16Reg
            | $crate::SelectedInstructionKind::PackedPackInLanesI32x8ToI16x16Reg
            | $crate::SelectedInstructionKind::PackedUnpackLowDoublewordsI16x16Reg
            | $crate::SelectedInstructionKind::PackedUnpackHighDoublewordsI16x16Reg
            | $crate::SelectedInstructionKind::PackedUnpackLowQuadwordsI16x16Reg
            | $crate::SelectedInstructionKind::PackedUnpackHighQuadwordsI16x16Reg
            | $crate::SelectedInstructionKind::PackedNarrowPairInLanesI16x16ToU8x32Reg
            | $crate::SelectedInstructionKind::PackedWidenLowInLanesU8x32Reg
            | $crate::SelectedInstructionKind::PackedWidenHighInLanesU8x32Reg
            | $crate::SelectedInstructionKind::PackedWidenU8x8ToI32x8Reg
            | $crate::SelectedInstructionKind::PackedUnpackLowBytesU8x32Reg
            | $crate::SelectedInstructionKind::PackedUnpackHighBytesU8x32Reg
            | $crate::SelectedInstructionKind::PackedUnpackLowBytesU8x16Reg
            | $crate::SelectedInstructionKind::PackedUnpackHighBytesU8x16Reg
            | $crate::SelectedInstructionKind::PackedWidenAddU8x8ToI16x8Reg
            | $crate::SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8Reg
            | $crate::SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg
            | $crate::SelectedInstructionKind::PackedWidenMulHighU8x16ToU16x8Reg
            | $crate::SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg
            | $crate::SelectedInstructionKind::PackedWidenMulAddHighU8x16ToU16x8Reg
            | $crate::SelectedInstructionKind::PackedWidenMulI16x4ToI32x4Reg
            | $crate::SelectedInstructionKind::PackedWidenMulHighI16x8ToI32x4Reg
            | $crate::SelectedInstructionKind::PackedWidenMulAddI16x4ToI32x4Reg
            | $crate::SelectedInstructionKind::PackedWidenMulAddHighI16x8ToI32x4Reg
            | $crate::SelectedInstructionKind::PackedWidenMulI32x2ToI64x2Reg
            | $crate::SelectedInstructionKind::PackedWidenMulHighI32x4ToI64x2Reg
            | $crate::SelectedInstructionKind::PackedWidenMulU32x2ToU64x2Reg
            | $crate::SelectedInstructionKind::PackedWidenMulHighU32x4ToU64x2Reg
            | $crate::SelectedInstructionKind::PackedWidenMulAddI32x2ToI64x2Reg
            | $crate::SelectedInstructionKind::PackedWidenMulAddHighI32x4ToI64x2Reg
            | $crate::SelectedInstructionKind::PackedWidenMulAddU32x2ToU64x2Reg
            | $crate::SelectedInstructionKind::PackedWidenMulAddHighU32x4ToU64x2Reg
    };
    (packed_permutation) => {
        $crate::SelectedInstructionKind::PackedInsertHigh256Of512Reg
            | $crate::SelectedInstructionKind::PackedExtract256Of512Reg { .. }
            | $crate::SelectedInstructionKind::PackedDeinterleave3U8x16
            | $crate::SelectedInstructionKind::PackedInterleave3U8x16
            | $crate::SelectedInstructionKind::PackedDeinterleave4U8x16
            | $crate::SelectedInstructionKind::PackedInterleave4U8x16
            | $crate::SelectedInstructionKind::PackedInterleave4U8x8
            | $crate::SelectedInstructionKind::PackedShuffleI16x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedTableLookup2U8x16Reg
            | $crate::SelectedInstructionKind::PackedTblU8x16Reg
            | $crate::SelectedInstructionKind::PackedTblU8x16RawReg
            | $crate::SelectedInstructionKind::PackedAlignRightBytesU8x16Reg { .. }
            | $crate::SelectedInstructionKind::PackedShuffleU32x4Reg { .. }
            | $crate::SelectedInstructionKind::PackedPermuteVarI32x8Reg
            | $crate::SelectedInstructionKind::PackedShuffleBytesU8x32Reg
            | $crate::SelectedInstructionKind::PackedBlendHalvesI256Reg
            | $crate::SelectedInstructionKind::PackedInsertHigh128Of256Reg
            | $crate::SelectedInstructionKind::PackedExtractLow128Of256Reg
            | $crate::SelectedInstructionKind::PackedExtractHigh128Of256Reg
            | $crate::SelectedInstructionKind::PackedAlignRightBytesU8x32Reg { .. }
            | $crate::SelectedInstructionKind::PackedPermute2x128I16x16Reg { .. }
            | $crate::SelectedInstructionKind::PackedShuffleGeneralI16x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs
            | $crate::SelectedInstructionKind::PackedInterleave3U8x16RegsToMem
            | $crate::SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs
            | $crate::SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
            | $crate::SelectedInstructionKind::PackedInterleave4U8x8RegsToMem
    };
    (packed_bitwise) => {
        $crate::SelectedInstructionKind::Vpternlogd128 { .. }
            | $crate::SelectedInstructionKind::Vpternlogd256 { .. }
            | $crate::SelectedInstructionKind::Vpternlogd512 { .. }
            | $crate::SelectedInstructionKind::PackedBitAndI16x8Reg
            | $crate::SelectedInstructionKind::PackedBitAndNotI16x8Reg
            | $crate::SelectedInstructionKind::PackedBitXorU64x2Reg
            | $crate::SelectedInstructionKind::PackedClmulStepU64x2Reg
            | $crate::SelectedInstructionKind::PackedClmulProductU64x2Reg { .. }
            | $crate::SelectedInstructionKind::PackedUnaryRoundReg { .. }
            | $crate::SelectedInstructionKind::PackedBinaryRoundReg { .. }
            | $crate::SelectedInstructionKind::PackedTernaryRoundReg { .. }
            | $crate::SelectedInstructionKind::PackedClmulXorU64x2Reg
            | $crate::SelectedInstructionKind::PackedBitSelectI16x8Reg
            | $crate::SelectedInstructionKind::PackedBitOrU8x16Reg
            | $crate::SelectedInstructionKind::PackedBitAndU8x16Reg
            | $crate::SelectedInstructionKind::PackedBitAndU32x4Reg
            | $crate::SelectedInstructionKind::PackedBitAndNotU32x4Reg
            | $crate::SelectedInstructionKind::PackedBitXorU32x4Reg
            | $crate::SelectedInstructionKind::PackedBitOrU32x4Reg
            | $crate::SelectedInstructionKind::PackedAndNotU8x32Reg
            | $crate::SelectedInstructionKind::PackedXorU8x32Reg
            | $crate::SelectedInstructionKind::PackedAndU8x32Reg
            | $crate::SelectedInstructionKind::PackedOrU8x32Reg
    };
    (packed_register) => {
        $crate::SelectedInstructionKind::PackedAesEncryptRound
            | $crate::SelectedInstructionKind::PackedAesEncryptLastRound
            | $crate::SelectedInstructionKind::PackedAesDecryptRound
            | $crate::SelectedInstructionKind::PackedAesDecryptLastRound
            | $crate::SelectedInstructionKind::PackedSha256Message1
            | $crate::SelectedInstructionKind::PackedSha256Message2
            | $crate::SelectedInstructionKind::PackedIntegerBinary512 { .. }
            | $crate::SelectedInstructionKind::PackedIntegerUnary512 { .. }
            | $crate::SelectedInstructionKind::PackedBroadcastGpr512 { .. }
            | $crate::SelectedInstructionKind::PackedUsdotAddU8I8x64ToI32x16
            | $crate::SelectedInstructionKind::PackedSha256Rounds2
            | $crate::SelectedInstructionKind::PackedMovemaskU8x16
            | $crate::SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4
            | $crate::SelectedInstructionKind::PackedMaterializeZero
            | $crate::SelectedInstructionKind::PackedFromGpr64ZeroExtend
            | $crate::SelectedInstructionKind::PackedBroadcastGpr { .. }
            | $crate::SelectedInstructionKind::PackedToGpr64
            | $crate::SelectedInstructionKind::PackedHighToGpr64
            | $crate::SelectedInstructionKind::PackedLaneToGpr { .. }
            | $crate::SelectedInstructionKind::PackedMovemaskU8x16Reg
            | $crate::SelectedInstructionKind::PackedMovemaskU8x32Reg
            | $crate::SelectedInstructionKind::PackedMovemaskU32x4Reg
            | $crate::SelectedInstructionKind::PackedMovemaskU64x2Reg
            | $crate::SelectedInstructionKind::Float64ToVector128
            | $crate::SelectedInstructionKind::Vector128ToFloat64
            | $crate::SelectedInstructionKind::PackedFromGpr64Pair
            | $crate::SelectedInstructionKind::PackedUdotU8x16ToU32x4Reg
            | $crate::SelectedInstructionKind::PackedDifferenceReg { .. }
            | $crate::SelectedInstructionKind::PackedSanitizeTblIndicesU8x16Reg
            | $crate::SelectedInstructionKind::PackedCopy128Reg
            | $crate::SelectedInstructionKind::VZeroUpper
            | $crate::SelectedInstructionKind::PackedMaterializeZero256
            | $crate::SelectedInstructionKind::PackedMaterializeZero512
            | $crate::SelectedInstructionKind::PackedBroadcastGpr256 { .. }
            | $crate::SelectedInstructionKind::PackedBroadcastLoad64To256 { .. }
            | $crate::SelectedInstructionKind::PackedBroadcastLoad128To256 { .. }
            | $crate::SelectedInstructionKind::PackedCopy512Reg
            | $crate::SelectedInstructionKind::PackedCopy256Reg
            | $crate::SelectedInstructionKind::PackedSdotAddI8x32ToI32x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedUsdotAddU8I8x32ToI32x8Reg
            | $crate::SelectedInstructionKind::PackedAvxVnniDotAddU8I8x32Reg { .. }
            | $crate::SelectedInstructionKind::PackedEqualU8x32Reg
            | $crate::SelectedInstructionKind::PackedConcatU8x8Reg
            | $crate::SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg
            | $crate::SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg
            | $crate::SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4Reg
            | $crate::SelectedInstructionKind::PackedSseBinary128Reg { .. }
            | $crate::SelectedInstructionKind::PackedSseUnary128Reg { .. }
            | $crate::SelectedInstructionKind::PackedSseMaterializeZero
            | $crate::SelectedInstructionKind::PackedSadU8x32Reg
            | $crate::SelectedInstructionKind::PackedReduceIntReg { .. }
            | $crate::SelectedInstructionKind::PackedReduceFloatReg { .. }
    };
    (scalar_float) => {
        $crate::SelectedInstructionKind::NearestIeeeFloatArithmetic { .. }
            | $crate::SelectedInstructionKind::ScalarFloatBinaryReg { .. }
            | $crate::SelectedInstructionKind::ScalarFloatUnaryReg { .. }
            | $crate::SelectedInstructionKind::ScalarFloatCompareReg { .. }
            | $crate::SelectedInstructionKind::CopyFloat64
            | $crate::SelectedInstructionKind::ScalarFloatCompareFlags { .. }
            | $crate::SelectedInstructionKind::FloatResultPolicy { .. }
            | $crate::SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
            | $crate::SelectedInstructionKind::Float32ToBits
            | $crate::SelectedInstructionKind::Float64ToBits
            | $crate::SelectedInstructionKind::BitsToFloat32
            | $crate::SelectedInstructionKind::BitsToFloat64
            | $crate::SelectedInstructionKind::SaveFloatingControl { .. }
            | $crate::SelectedInstructionKind::RestoreFloatingControl { .. }
    };
    (system) => {
        $crate::SelectedInstructionKind::RegisterAccess { .. }
            | $crate::SelectedInstructionKind::InstalledInterruptCpuCheck { .. }
            | $crate::SelectedInstructionKind::InstalledInterruptTaskCommit { .. }
            | $crate::SelectedInstructionKind::InstalledInterruptTablePublication { .. }
            | $crate::SelectedInstructionKind::PortWrite { .. }
            | $crate::SelectedInstructionKind::AccessorScalarAccess { .. }
            | $crate::SelectedInstructionKind::AtomicFence
            | $crate::SelectedInstructionKind::AtomicAccess { .. }
            | $crate::SelectedInstructionKind::Crash
            | $crate::SelectedInstructionKind::PrivilegedCrash
    };
    (byte_sequence) => {
        $crate::SelectedInstructionKind::CopyBytes
            | $crate::SelectedInstructionKind::VectorCopyBytes
            | $crate::SelectedInstructionKind::StreamingCopy
            | $crate::SelectedInstructionKind::ZeroBytes
            | $crate::SelectedInstructionKind::VectorZeroBytes
            | $crate::SelectedInstructionKind::LoadEncodedScalar
            | $crate::SelectedInstructionKind::StoreEncodedScalar
            | $crate::SelectedInstructionKind::ScanByteSequence { .. }
            | $crate::SelectedInstructionKind::CompareByteSequences
    };
    (frame_access) => {
        $crate::SelectedInstructionKind::Load8Frame { .. }
            | $crate::SelectedInstructionKind::Load16Frame { .. }
            | $crate::SelectedInstructionKind::Load32Frame { .. }
            | $crate::SelectedInstructionKind::Load64Frame { .. }
            | $crate::SelectedInstructionKind::Store8Frame { .. }
            | $crate::SelectedInstructionKind::Store16Frame { .. }
            | $crate::SelectedInstructionKind::Store32Frame { .. }
            | $crate::SelectedInstructionKind::LoadFloat64Frame { .. }
            | $crate::SelectedInstructionKind::StoreFloat64Frame { .. }
            | $crate::SelectedInstructionKind::FrameAddress { .. }
    };
    (memory) => {
        $crate::SelectedInstructionKind::LoadPacked { .. }
            | $crate::SelectedInstructionKind::StorePacked { .. }
            | $crate::SelectedInstructionKind::Store { .. }
            | $crate::SelectedInstructionKind::AddressOffset { .. }
            | $crate::SelectedInstructionKind::ByteViewAddress
            | $crate::SelectedInstructionKind::Load8Indexed
            | $crate::SelectedInstructionKind::Load16Indexed
            | $crate::SelectedInstructionKind::Load32Indexed
            | $crate::SelectedInstructionKind::Load64Indexed
            | $crate::SelectedInstructionKind::LoadIndexed { .. }
            | $crate::SelectedInstructionKind::StoreIndexed { .. }
            | $crate::SelectedInstructionKind::CompareMemI64 { .. }
            | $crate::SelectedInstructionKind::CompareMemI64Immediate { .. }
            | $crate::SelectedInstructionKind::AddMemI64 { .. }
            | $crate::SelectedInstructionKind::Load64 { .. }
            | $crate::SelectedInstructionKind::Load64Pair { .. }
            | $crate::SelectedInstructionKind::Store64Pair { .. }
            | $crate::SelectedInstructionKind::Load8 { .. }
            | $crate::SelectedInstructionKind::Load16 { .. }
            | $crate::SelectedInstructionKind::Load32 { .. }
            | $crate::SelectedInstructionKind::Store64 { .. }
            | $crate::SelectedInstructionKind::ImageAddress { .. }
    };
    (branch) => {
        $crate::SelectedInstructionKind::ConditionalBranchNonZero
            | $crate::SelectedInstructionKind::ConditionalBranchZero
            | $crate::SelectedInstructionKind::BranchIfNonZeroI64
            | $crate::SelectedInstructionKind::BranchIfZeroI64
            | $crate::SelectedInstructionKind::ConditionalBranchU64LessThan
            | $crate::SelectedInstructionKind::ConditionalBranchI64LessThan
            | $crate::SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
            | $crate::SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual
            | $crate::SelectedInstructionKind::ConditionalBranchU64LessOrEqual
            | $crate::SelectedInstructionKind::ConditionalBranchU64GreaterThan
            | $crate::SelectedInstructionKind::Jump
    };
    (call_return) => {
        $crate::SelectedInstructionKind::InvokeNoNormal { .. }
            | $crate::SelectedInstructionKind::TailCall { .. }
            | $crate::SelectedInstructionKind::HostedExitProcessI32
            | $crate::SelectedInstructionKind::HostedWriteByteI32 { .. }
            | $crate::SelectedInstructionKind::CallUnit { .. }
            | $crate::SelectedInstructionKind::ReturnScalar
            | $crate::SelectedInstructionKind::ReturnAggregate { .. }
            | $crate::SelectedInstructionKind::ReturnUnit
            | $crate::SelectedInstructionKind::CallScalar { .. }
            | $crate::SelectedInstructionKind::NormalizedForeignCall { .. }
            | $crate::SelectedInstructionKind::CallAggregate { .. }
    };
    (comparison) => {
        $crate::SelectedInstructionKind::CompareI64Zero
            | $crate::SelectedInstructionKind::CompareI64
            | $crate::SelectedInstructionKind::CompareShiftedI64 { .. }
            | $crate::SelectedInstructionKind::CompareShiftedI32 { .. }
            | $crate::SelectedInstructionKind::TestShiftedI64 { .. }
            | $crate::SelectedInstructionKind::TestShiftedI32 { .. }
            | $crate::SelectedInstructionKind::CompareI64Immediate { .. }
            | $crate::SelectedInstructionKind::ConditionalCompareI64 { .. }
            | $crate::SelectedInstructionKind::ConditionalCompareI64Immediate { .. }
            | $crate::SelectedInstructionKind::MaterializeBooleanEqual
            | $crate::SelectedInstructionKind::MaterializeBooleanNotEqual
            | $crate::SelectedInstructionKind::MaterializeBooleanU64LessThan
            | $crate::SelectedInstructionKind::MaterializeBooleanI64LessThan
            | $crate::SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
            | $crate::SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
            | $crate::SelectedInstructionKind::SelectTransformedI64 { .. }
            | $crate::SelectedInstructionKind::SelectI64 { .. }
    };
    (bit_count) => {
        $crate::SelectedInstructionKind::LzcntU64
            | $crate::SelectedInstructionKind::LzcntU32
            | $crate::SelectedInstructionKind::LeadingZerosNonZeroU64
            | $crate::SelectedInstructionKind::LeadingZerosNonZeroU32
            | $crate::SelectedInstructionKind::TrailingZerosNonZeroU64
            | $crate::SelectedInstructionKind::TrailingZerosNonZeroU32
            | $crate::SelectedInstructionKind::Bmi1TrailingZerosU64
            | $crate::SelectedInstructionKind::Bmi1TrailingZerosU32
            | $crate::SelectedInstructionKind::TrailingZerosU64
            | $crate::SelectedInstructionKind::TrailingZerosU32
            | $crate::SelectedInstructionKind::LeadingZerosU64
            | $crate::SelectedInstructionKind::LeadingZerosU32
            | $crate::SelectedInstructionKind::SwapBytesU64
            | $crate::SelectedInstructionKind::SwapBytesU32
            | $crate::SelectedInstructionKind::CountOnesU64
            | $crate::SelectedInstructionKind::CountOnesU32
            | $crate::SelectedInstructionKind::Sse42CountOnesU64
            | $crate::SelectedInstructionKind::Sse42CountOnesU32
    };
    (shift) => {
        $crate::SelectedInstructionKind::AddShiftedLeftI64 { .. }
            | $crate::SelectedInstructionKind::ShiftedAluI64 { .. }
            | $crate::SelectedInstructionKind::ShiftedAluI32 { .. }
            | $crate::SelectedInstructionKind::WrappingShiftLeftI64
            | $crate::SelectedInstructionKind::WrappingShiftRightI64
            | $crate::SelectedInstructionKind::WrappingShiftRightU64
            | $crate::SelectedInstructionKind::Bmi2WrappingShiftI64 { .. }
            | $crate::SelectedInstructionKind::Bmi2ExactShiftI64 { .. }
            | $crate::SelectedInstructionKind::ExactShiftLeftI64 { .. }
            | $crate::SelectedInstructionKind::ExactShiftRightI64 { .. }
            | $crate::SelectedInstructionKind::ExactShiftRightU64 { .. }
            | $crate::SelectedInstructionKind::ShiftLeftI64Immediate { .. }
            | $crate::SelectedInstructionKind::ShiftRightU64Immediate { .. }
            | $crate::SelectedInstructionKind::ShiftRightI64Immediate { .. }
            | $crate::SelectedInstructionKind::RotateRightI64Immediate { .. }
            | $crate::SelectedInstructionKind::RotateRightI32Immediate { .. }
            | $crate::SelectedInstructionKind::ExtractBitsU64 { .. }
    };
    (extension) => {
        $crate::SelectedInstructionKind::ZeroExtendU8
            | $crate::SelectedInstructionKind::ZeroExtendU32
            | $crate::SelectedInstructionKind::ZeroExtendU16
            | $crate::SelectedInstructionKind::ExtendIntegerWord(..)
            | $crate::SelectedInstructionKind::SignExtendI8
            | $crate::SelectedInstructionKind::SignExtendI16
            | $crate::SelectedInstructionKind::SignExtendI32
    };
    (bitwise) => {
        $crate::SelectedInstructionKind::Bmi1AndnI64
            | $crate::SelectedInstructionKind::Bmi1BlsrI64
            | $crate::SelectedInstructionKind::Bmi2BzhiU64
            | $crate::SelectedInstructionKind::BitwiseAndI64
            | $crate::SelectedInstructionKind::BitwiseOrI64
            | $crate::SelectedInstructionKind::BitwiseXorI64
            | $crate::SelectedInstructionKind::BitwiseNotI64
            | $crate::SelectedInstructionKind::BitwiseAndI64Mask { .. }
            | $crate::SelectedInstructionKind::BitwiseAndI64Immediate { .. }
            | $crate::SelectedInstructionKind::BitwiseOrI64Immediate { .. }
            | $crate::SelectedInstructionKind::BitwiseXorI64Immediate { .. }
    };
    (division) => {
        $crate::SelectedInstructionKind::ExactDivideU64 { .. }
            | $crate::SelectedInstructionKind::ExactRemainderU64 { .. }
            | $crate::SelectedInstructionKind::WrappingRemainderI64 { .. }
            | $crate::SelectedInstructionKind::WrappingDivideI64 { .. }
            | $crate::SelectedInstructionKind::ExactDivideI64 { .. }
            | $crate::SelectedInstructionKind::ExactRemainderI64 { .. }
            | $crate::SelectedInstructionKind::SaturatingDivide { .. }
            | $crate::SelectedInstructionKind::SaturatingRemainder { .. }
    };
    (integer_arithmetic) => {
        $crate::SelectedInstructionKind::MultiplyAddI64
            | $crate::SelectedInstructionKind::MultiplyHighU64
            | $crate::SelectedInstructionKind::MultiplyHighI64
            | $crate::SelectedInstructionKind::SaturatingAdd { .. }
            | $crate::SelectedInstructionKind::SaturatingSubtract { .. }
            | $crate::SelectedInstructionKind::SaturatingMultiply { .. }
            | $crate::SelectedInstructionKind::TrappingInteger { .. }
            | $crate::SelectedInstructionKind::WrappingAddI64
            | $crate::SelectedInstructionKind::WrappingSubtractI64
            | $crate::SelectedInstructionKind::WrappingMultiplyI64
            | $crate::SelectedInstructionKind::ExactAddI64 { .. }
            | $crate::SelectedInstructionKind::ExactSubtractI64 { .. }
            | $crate::SelectedInstructionKind::ExactMultiplyI64 { .. }
            | $crate::SelectedInstructionKind::ExactAddI64Immediate { .. }
            | $crate::SelectedInstructionKind::ExactMultiplyI64Immediate { .. }
            | $crate::SelectedInstructionKind::WrappingMultiplyI64Immediate { .. }
            | $crate::SelectedInstructionKind::ExactSubtractI64Immediate { .. }
            | $crate::SelectedInstructionKind::WrappingSubtractI64Immediate { .. }
            | $crate::SelectedInstructionKind::WrappingAddI64Immediate { .. }
    };
}

#[macro_export]
macro_rules! exact_shift_i64_pair_pattern {
    () => {
        $crate::SelectedInstructionKind::ExactShiftLeftI64 { .. }
            | $crate::SelectedInstructionKind::ExactShiftRightI64 { .. }
    };
}

#[macro_export]
macro_rules! saturating_add_or_subtract_pattern {
    () => {
        $crate::SelectedInstructionKind::SaturatingAdd { .. }
            | $crate::SelectedInstructionKind::SaturatingSubtract { .. }
    };
}

#[macro_export]
macro_rules! load_width_triple_pattern {
    ($($fields:tt)*) => {
        $crate::SelectedInstructionKind::Load8 { $($fields)* }
            | $crate::SelectedInstructionKind::Load16 { $($fields)* }
            | $crate::SelectedInstructionKind::Load32 { $($fields)* }
    };
}

#[macro_export]
macro_rules! selected_call_pattern {
    ($($fields:tt)*) => {
        $crate::SelectedInstructionKind::InvokeNoNormal { $($fields)* }
            | $crate::SelectedInstructionKind::TailCall { $($fields)* }
            | $crate::SelectedInstructionKind::CallAggregate { $($fields)* }
            | $crate::SelectedInstructionKind::CallScalar { $($fields)* }
            | $crate::SelectedInstructionKind::CallUnit { $($fields)* }
    };
}

#[macro_export]
macro_rules! hosted_slot_quad_pattern {
    ($($fields:tt)*) => {
        $crate::SelectedInstructionKind::HostedWriteByteI32 { $($fields)* }
            | $crate::SelectedInstructionKind::RestoreFloatingControl { $($fields)* }
            | $crate::SelectedInstructionKind::SaveFloatingControl { $($fields)* }
    };
}

#[macro_export]
macro_rules! exact_add_or_sub_pair_pattern {
    ($($fields:tt)*) => {
        $crate::SelectedInstructionKind::ExactAddI64Immediate { $($fields)* }
            | $crate::SelectedInstructionKind::ExactSubtractI64Immediate { $($fields)* }
    };
}

#[macro_export]
macro_rules! exact_wrapping_divrem_set_pattern {
    ($($fields:tt)*) => {
        $crate::SelectedInstructionKind::ExactDivideI64 { $($fields)* }
            | $crate::SelectedInstructionKind::ExactRemainderI64 { $($fields)* }
            | $crate::SelectedInstructionKind::ExactRemainderU64 { $($fields)* }
            | $crate::SelectedInstructionKind::WrappingDivideI64 { $($fields)* }
            | $crate::SelectedInstructionKind::WrappingRemainderI64 { $($fields)* }
    };
}

mod accessor_scalar;
pub use accessor_scalar::AccessorScalarForm;

mod float_result_policy;
pub use float_result_policy::{FloatResultPolicyForm, FloatResultPolicyKind};

mod ieee_float_arithmetic;
pub use ieee_float_arithmetic::{
    IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, IeeeFloatBinaryOperation,
    IeeeFloatFormat, IeeeFloatIntegerCarrier, IeeeFloatRoundingDirection, IeeeFloatToIntegerDomain,
    float_bit_transfer_properties, ieee_float_arithmetic_is_trapping, is_float_bit_transfer,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedShuffleFastPattern {
    InterleaveLowWords,
    InterleaveHighWords,
    InterleaveLowDoublewords,
    InterleaveHighDoublewords,
    InterleaveLowQuadwords,
    InterleaveHighQuadwords,
    LowPairDuplicateLow,
    LowPairDuplicateHigh,
    HighPairDuplicateLow,
    HighPairDuplicateHigh,
}

impl PackedShuffleFastPattern {
    pub const ALL: [([u8; 8], Self); 10] = [
        ([0, 8, 1, 9, 2, 10, 3, 11], Self::InterleaveLowWords),
        ([4, 12, 5, 13, 6, 14, 7, 15], Self::InterleaveHighWords),
        ([0, 1, 8, 9, 2, 3, 10, 11], Self::InterleaveLowDoublewords),
        (
            [4, 5, 12, 13, 6, 7, 14, 15],
            Self::InterleaveHighDoublewords,
        ),
        ([0, 1, 2, 3, 8, 9, 10, 11], Self::InterleaveLowQuadwords),
        ([4, 5, 6, 7, 12, 13, 14, 15], Self::InterleaveHighQuadwords),
        ([0, 1, 8, 9, 0, 1, 8, 9], Self::LowPairDuplicateLow),
        ([2, 3, 10, 11, 2, 3, 10, 11], Self::LowPairDuplicateHigh),
        ([4, 5, 12, 13, 4, 5, 12, 13], Self::HighPairDuplicateLow),
        ([6, 7, 14, 15, 6, 7, 14, 15], Self::HighPairDuplicateHigh),
    ];

    pub fn from_lanes(lanes: [u8; 8]) -> Option<Self> {
        Self::ALL
            .into_iter()
            .find_map(|(pattern, kind)| (pattern == lanes).then_some(kind))
    }
}

mod packed_byte_width;
pub use packed_byte_width::PackedByteWidth;

/// Encodable AArch64 scalar float immediate forms (`movi d, #0` or `fmov d/s, #imm8`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aarch64ScalarFloatImmediate {
    Zero,
    FmovImm8(u8),
}

/// Returns the AArch64 scalar FP immediate form when `bits` encodes either `+0.0`
/// or a valid ARMv8-A `FMOV (scalar, immediate)` 8-bit floating-point constant.
pub fn aarch64_scalar_float_immediate_encoding(
    format: semantic_vocabulary::IeeeFloatFormat,
    bits: u64,
) -> Option<Aarch64ScalarFloatImmediate> {
    if bits == 0 {
        return Some(Aarch64ScalarFloatImmediate::Zero);
    }
    let (unused_mask, exp_shift, exp_mask, bias_mid, sign_shift, frac_shift) = match format {
        semantic_vocabulary::IeeeFloatFormat::Binary64 => {
            (0x0000_ffff_ffff_ffff, 52, 0x7ff, 0x400, 63, 48)
        }
        semantic_vocabulary::IeeeFloatFormat::Binary32 => {
            (0xffff_ffff_0007_ffff, 23, 0xff, 0x80, 31, 19)
        }
    };
    if (bits & unused_mask) != 0 {
        return None;
    }
    let exp = (bits >> exp_shift) & exp_mask;
    if !(bias_mid - 4..=bias_mid + 3).contains(&exp) {
        return None;
    }
    let sign_bit = ((bits >> sign_shift) & 1) as u8;
    let inverted_exp_top = u8::from(exp < bias_mid);
    let cd = (exp & 0x3) as u8;
    let efgh = ((bits >> frac_shift) & 0xf) as u8;
    Some(Aarch64ScalarFloatImmediate::FmovImm8(
        (sign_bit << 7) | (inverted_exp_top << 6) | (cd << 4) | efgh,
    ))
}

/// Encodes `value` as the 13-bit `(N << 12) | (immr << 6) | imms` field of an
/// ARMv8-A 64-bit logical immediate instruction (`AND`/`ORR`/`EOR Xd, Xn, #imm`),
/// returning `None` when `value` is not a valid repeating bitmask immediate.
pub const fn aarch64_logical_immediate_encoding(mut value: u64) -> Option<u32> {
    if value == 0 || value == u64::MAX {
        return None;
    }
    let mut size: u32 = 64;
    while size > 2 {
        let half = size / 2;
        let half_mask = (1u64 << half) - 1;
        if (value & half_mask) == ((value >> half) & half_mask) {
            size = half;
            value &= half_mask;
        } else {
            break;
        }
    }
    let elem_mask = if size == 64 {
        u64::MAX
    } else {
        (1u64 << size) - 1
    };
    let element = value & elem_mask;
    if element == 0 || element == elem_mask {
        return None;
    }
    let ones = element.count_ones();
    let (shift_right, rot) = if (element & 1) == 0 {
        let tz = element.trailing_zeros();
        (tz, element >> tz)
    } else {
        let inv = (!element) & elem_mask;
        let start = size - (inv.leading_zeros() - (64 - size));
        let start = if start == size { 0 } else { start };
        let rot = if start == 0 {
            element
        } else {
            ((element >> start) | (element << (size - start))) & elem_mask
        };
        (start, rot)
    };
    // `elem != 0 && elem != elem_mask` guarantees `1 <= ones < size <= 64`.
    let expected = (1u64 << ones) - 1;
    if rot != expected {
        return None;
    }
    let n_bit = if size == 64 { 1 } else { 0 };
    // `size` is always a power of two in `{2, 4, 8, 16, 32, 64}`.
    let immr = (size - shift_right) & (size - 1);
    let imms = ((!(size * 2 - 1)) & 0x3f) | (ones - 1);
    Some((n_bit << 12) | (immr << 6) | imms)
}

/// One canonical constant recipe for the selector and encoder. An ORR with
/// immediate uses SP as destination 31. Keep move-wide encodings there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Aarch64Materialization {
    Wide {
        inverted: bool, // `true` starts with `MOVN`, `false` starts with `MOVZ`.
        words: u8,      // Total 32-bit instructions emitted (`1..=4`).
    },
    Logical {
        field: u32,      // 13-bit `(N << 12) | (immr << 6) | imms` ORR-immediate encoding.
        is_32_bit: bool, // `true` emits `ORR Wd, WZR, #imm` (zeroing bits 63..32).
        patches: u8,     // Bitmask (bits 0..4) of 16-bit halfwords patched with `MOVK Xd`.
    },
    Invert32 {
        immediate: u16, // Inverted 16-bit immediate for `MOVN Wd, #imm, lsl #(halfword * 16)`.
        halfword: u8,   // Halfword index `0` or `1` inside the low 32 bits.
        patches: u8,    // Bitmask (bits 0..4) of 16-bit halfwords patched with `MOVK Xd`.
    },
}

impl Aarch64Materialization {
    pub const fn word_count(self) -> u8 {
        match self {
            Self::Wide { words, .. } => words,
            Self::Logical { patches, .. } | Self::Invert32 { patches, .. } => {
                1 + patches.count_ones() as u8
            }
        }
    }
}

/// Each set bit identifies one MOVK X replacement after the first instruction.
const fn differing_halfwords(difference: u64) -> u8 {
    ((difference as u16 != 0) as u8)
        | (((difference >> 16) as u16 != 0) as u8) << 1
        | (((difference >> 32) as u16 != 0) as u8) << 2
        | (((difference >> 48) as u16 != 0) as u8) << 3
}

const fn consider_logical_seed(
    value: u64,
    seed: u64,
    best: Aarch64Materialization,
) -> Aarch64Materialization {
    let patches = differing_halfwords(value ^ seed);
    if 1 + patches.count_ones() < best.word_count() as u32
        && let Some(field) = aarch64_logical_immediate_encoding(seed)
    {
        return Aarch64Materialization::Logical {
            field,
            is_32_bit: false,
            patches,
        };
    }
    best
}

const fn consider_narrow_seed(value: u64, best: Aarch64Materialization) -> Aarch64Materialization {
    // W writes clear the high half. Replacing either low halfword as well
    // would cost at least as many words as starting with MOVZ X.
    let low = value as u32 as u64;
    let patches = differing_halfwords(value ^ low);
    if 1 + patches.count_ones() >= best.word_count() as u32 {
        return best;
    }
    if let Some(field) = aarch64_logical_immediate_encoding(low | (low << 32)) {
        return Aarch64Materialization::Logical {
            field,
            is_32_bit: true,
            patches,
        };
    }
    if low >> 16 == u16::MAX as u64 {
        return Aarch64Materialization::Invert32 {
            immediate: !low as u16,
            halfword: 0,
            patches,
        };
    }
    if low as u16 == u16::MAX {
        return Aarch64Materialization::Invert32 {
            immediate: !(low >> 16) as u16,
            halfword: 1,
            patches,
        };
    }
    best
}

const fn possible_mask_pair(value: u64) -> bool {
    // A four-word wide recipe has four mixed halfwords. A sub-32-bit
    // period repeats one halfword. Otherwise two distinct retained lanes
    // must each use one of the only two transitions in a circular run.
    let adjacent = value ^ value.rotate_right(16);
    let opposite = value ^ value.rotate_right(32);
    if differing_halfwords(adjacent) != 15 || differing_halfwords(opposite) != 15 {
        return true;
    }
    let transitions = (value ^ (value >> 1)) & 0x7fff_7fff_7fff_7fff;
    let mut singles = 0;
    let mut shift = 0;
    while shift < 64 {
        singles += ((transitions >> shift) as u16).is_power_of_two() as u8;
        shift += 16;
    }
    singles >= 2
}

/// A strict improvement retains at least two halfwords. Rotate each adjacent
/// pair to the bottom. Periods up to 32 repeat that pair. For a 64-bit run,
/// fill each missing span with the preceding bit. This adds no transitions to
/// the retained circular sequence. Uniform completions already lose to wide.
/// Opposite pairs need just two rotations. At most 16 X seeds are considered.
const fn consider_mask_patches(
    value: u64,
    mut best: Aarch64Materialization,
) -> Aarch64Materialization {
    if best.word_count() <= 2 || (best.word_count() == 4 && !possible_mask_pair(value)) {
        return best;
    }
    let mut shift = 0;
    while shift < 64 && best.word_count() > 2 {
        let rotated = value.rotate_right(shift);
        let pair = rotated as u32 as u64;
        let repeated = pair | (pair << 32);
        best = consider_logical_seed(value, repeated.rotate_left(shift), best);
        let triple = (((rotated << 16) as i64) >> 16) as u64;
        best = consider_logical_seed(value, triple.rotate_left(shift), best);
        if best.word_count() == 4 {
            let adjacent = pair as i32 as i64 as u64;
            best = consider_logical_seed(value, adjacent.rotate_left(shift), best);
            if shift < 32 {
                let first = rotated as u16;
                let second = (rotated >> 32) as u16;
                let low = first as i16 as i32 as u32 as u64;
                let high = second as i16 as i32 as u32 as u64;
                let opposite = low | (high << 32);
                best = consider_logical_seed(value, opposite.rotate_left(shift), best);
                if first == second {
                    let uniform = first as u64 * 0x0001_0001_0001_0001;
                    best = consider_logical_seed(value, uniform, best);
                }
            }
        }
        shift += 16;
    }
    best
}

/// Preserve MOVZ/MOVN X on ties, then prefer exact X masks and W seeds.
pub const fn aarch64_materialization(value: u64, register: u8) -> Aarch64Materialization {
    let nonzero = differing_halfwords(value).count_ones() as u8;
    let non_ones = differing_halfwords(!value).count_ones() as u8;
    let inverted = non_ones < nonzero;
    let words = if inverted { non_ones } else { nonzero };
    let wide = Aarch64Materialization::Wide {
        inverted,
        words: if words == 0 { 1 } else { words },
    };
    if register >= 31 || words <= 1 {
        return wide;
    }
    let full = consider_logical_seed(value, value, wide);
    if full.word_count() == 1 {
        return full;
    }
    consider_mask_patches(value, consider_narrow_seed(value, wide))
}

#[cfg(test)]
mod tests {
    use super::aarch64_logical_immediate_encoding;

    /// Reference ARMv8-A `DecodeBitMasks(N, imms, immr, true)` for 64-bit logical immediates.
    fn decode_bit_masks_64(imm13: u32) -> Option<u64> {
        let n = (imm13 >> 12) & 1;
        let immr = (imm13 >> 6) & 0x3f;
        let imms = imm13 & 0x3f;
        let not_imms = (!imms) & 0x3f;
        let combined = (n << 6) | not_imms;
        if combined == 0 {
            return None;
        }
        let len = 31 - combined.leading_zeros();
        if len < 1 {
            return None;
        }
        let levels = (1u32 << len) - 1;
        if (imms & levels) == levels {
            return None;
        }
        let esize = 1u32 << len;
        let s = imms & levels;
        let r = immr & levels;
        let welem = if s + 1 == 64 {
            u64::MAX
        } else {
            (1u64 << (s + 1)) - 1
        };
        let elem_mask = if esize == 64 {
            u64::MAX
        } else {
            (1u64 << esize) - 1
        };
        let rotated = if r == 0 {
            welem
        } else {
            ((welem >> r) | (welem << (esize - r))) & elem_mask
        };
        let mut out = 0u64;
        let mut shift = 0u32;
        while shift < 64 {
            out |= rotated << shift;
            shift += esize;
        }
        Some(out)
    }

    #[test]
    fn aarch64_logical_immediate_round_trips_all_valid_encodings() {
        let mut unique = Vec::new();
        for imm13 in 0u32..8192 {
            if let Some(decoded) = decode_bit_masks_64(imm13) {
                unique.push(decoded);
                let encoded = aarch64_logical_immediate_encoding(decoded)
                    .unwrap_or_else(|| panic!("expected encoding for {decoded:#018x}"));
                assert_eq!(
                    decode_bit_masks_64(encoded),
                    Some(decoded),
                    "round-trip mismatch for {decoded:#018x} (imm13={encoded:#x})"
                );
            }
        }
        unique.sort_unstable();
        unique.dedup();
        assert_eq!(unique.len(), 5334);

        for invalid in [
            0u64,
            u64::MAX,
            0xa5,
            0x5a,
            0x101,
            0x0102_0304_0506_0708,
            0x8000_0000_0000_0002,
        ] {
            assert_eq!(
                aarch64_logical_immediate_encoding(invalid),
                None,
                "invalid mask {invalid:#018x} must not encode"
            );
        }
    }
}

const _: () = assert!(std::mem::size_of::<SelectedInstructionKind>() <= 24);
const _: () = assert!(std::mem::align_of::<SelectedInstructionKind>() <= 8);
const _: () = assert!(std::mem::size_of::<SelectedInstruction>() <= 104);
const _: () = assert!(std::mem::align_of::<SelectedInstruction>() <= 8);

#[test]
fn selected_instruction_layout() {
    assert!(size_of::<SelectedInstructionKind>() <= 24);
    assert!(align_of::<SelectedInstructionKind>() <= 8);
    assert!(size_of::<SelectedInstruction>() <= 104);
    assert!(align_of::<SelectedInstruction>() <= 8);
}
