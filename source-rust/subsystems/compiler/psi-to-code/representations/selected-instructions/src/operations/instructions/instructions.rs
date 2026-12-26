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

mod effect_introspection;
mod evex;
mod operand_list;
mod scheduling_class;
mod slot_introspection;
mod vector_metadata;
pub use effect_introspection::{InstructionEffect, MemoryEffect, RematerializationClass};
pub use operand_list::SelectedOperands;
pub use register_model::RegisterUnitList;
pub use scheduling_class::InstructionSchedulingClass;
pub use slot_introspection::{FrameSlotAccess, FrameSlotAccessKind, InstructionSlotRef};
pub use vector_metadata::{VectorMemoryRole, VectorOpMetadata, VectorWidthBits};

use crate::SaturatingCarrier;
use crate::{MachineAlternativeFamily, MachineAlternativeKey};
use crate::{SelectedInstructionId, SelectedInstructionProvenance, SelectedOperand};
use optimization_core::AcceptedObligationFactIdentity;
use register_model::RegisterConstraintKey;
use semantic_vocabulary::{IntegerValue, MachineId, ObligationId, OperationId, PlaceId};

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
    pub const fn from_native(target: target_vocabulary::NativeCallTarget) -> Self {
        match target {
            target_vocabulary::NativeCallTarget::Machine(machine) => Self::Machine(machine),
            target_vocabulary::NativeCallTarget::Callable { contract, .. } => {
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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
    InvokeNoNormal {
        target: SelectedCallTarget,
    },
    TailCall {
        target: SelectedCallTarget,
    },
    RegisterAccess {
        operation: terminal_psi::RegisterOperation,
    },
    InstalledInterruptCpuCheck {
        gdt_bytes: u32,
    },
    InstalledInterruptTaskCommit {
        gdt_bytes: u32,
    },
    InstalledInterruptTablePublication {
        table_bytes: u32,
    },
    PortWrite {
        // Publication needs the declared service as well as the encoded operands.
        service: semantic_vocabulary::ServiceId,
        port: u16,
        value: u8,
    },
    AccessorScalarAccess {
        form: crate::AccessorScalarForm,
        contract: [u8; 32],
        byte_offset: u32,
    },
    AtomicFence,
    AtomicAccess {
        form: crate::AtomicForm,
    },
    NearestIeeeFloatArithmetic {
        form: crate::IeeeFloatArithmeticForm,
    },
    ScalarFloatBinaryReg {
        form: crate::IeeeFloatArithmeticForm,
    },
    ScalarFloatUnaryReg {
        form: crate::IeeeFloatArithmeticForm,
    },
    ScalarFloatCompareReg {
        form: crate::IeeeFloatArithmeticForm,
    },
    /// Copy a 64-bit scalar IEEE-754 floating-point register (`FLOAT64` -> `FLOAT64`),
    /// eliding to 0 bytes when source and destination receive the same physical register.
    CopyFloat64,
    /// Compare two scalar IEEE-754 floats in `VECTOR128` registers and set
    /// architectural condition flags directly (`fcmp d_lhs, d_rhs` / `fcmp s_lhs, s_rhs`)
    /// for a fused conditional branch terminator.
    ScalarFloatCompareFlags {
        format: semantic_vocabulary::IeeeFloatFormat,
    },
    FloatResultPolicy {
        form: crate::FloatResultPolicyForm,
    },
    Crash,
    PrivilegedCrash,
    PackedAddI16x8,
    PackedSubI16x8,
    PackedShuffleI16x8 {
        lanes: [u8; 8],
    },
    PackedShuffleGeneralI16x8 {
        lanes: [u8; 8],
    },
    PackedShiftRightArithmeticI16x8 {
        count: u8,
    },
    PackedWidenU8x8ToI16x8,
    PackedNarrowI16x8ToU8x8Saturating,
    PackedLoadI16x4ZeroExtend,
    PackedWidenU8x4ToI16x8,
    PackedNarrowI16x8ToU8x4Saturating,
    PackedAddU8x16,
    PackedMinI16x8,
    PackedCmpGtI16x8,
    PackedBitAndI16x8,
    PackedBitAndNotI16x8,
    PackedAddU32x4,
    PackedUdotU8x16ToU32x4,
    PackedBitXorU64x2,
    PackedClmulStepU64x2,
    PackedAesEncryptRound,
    PackedAesEncryptLastRound,
    PackedAesDecryptRound,
    PackedAesDecryptLastRound,
    PackedSha256Message1,
    PackedSha256Message2,
    PackedAddF32x4,
    PackedIntegerBinary512 { operation: IntegerBinary512 },
    PackedIntegerUnary512 { operation: IntegerUnary512 },
    PackedInsertHigh256Of512Reg,
    PackedExtract256Of512Reg { high: bool, linear_pack: bool },
    PackedWidenU8x32ToI16x32Reg,
    PackedBroadcastGpr512 { lane_bytes: u8 },
    PackedAddF32x16,
    PackedSubF32x4,
    PackedMulF32x4,
    PackedMulF32x16,
    PackedFmaF32x4,
    PackedUsdotAddU8I8x64ToI32x16,
    Vpternlogd128 { imm8: u8 },
    Vpternlogd256 { imm8: u8 },
    Vpternlogd512 { imm8: u8 },
    PackedFmaF32x16,
    PackedSha256Rounds2,
    PackedFmaF64x2,
    PackedTableLookup2U8x16,
    PackedAbsDiffI16x8,
    PackedMulI16x8,
    PackedTblU8x16,
    PackedBitOrU8x16,
    PackedMulI32x4,
    PackedShiftRightArithmeticI32x4 {
        count: u8,
    },
    PackedWidenI16x4ToI32x4,
    PackedNarrowI32x4ToI16x4Saturating,
    PackedSubI32x4,
    PackedPackI32x4PairToI16x8Saturating,
    PackedDeinterleave3U8x16,
    PackedInterleave3U8x16,
    PackedDeinterleave4U8x16,
    PackedInterleave4U8x16,
    PackedInterleave4U8x8,
    PackedConcatU8x8,
    PackedWidenAddU8x8ToI16x8,
    PackedWidenAddLowU8x16ToI16x8,
    PackedWidenAddHighU8x16ToI16x8,
    PackedNarrowPairI16x8ToU8x16Saturating,
    PackedWidenDupU8x4ToI16x8,
    PackedRoundingShiftRightArithmeticI32x4 {
        count: u8,
    },
    PackedWidenLowI16x8ToI32x4,
    PackedWidenHighI16x8ToI32x4,
    PackedCmpEqU8x16,
    PackedCmpGtI8x16,
    PackedBitAndU8x16,
    PackedMovemaskU8x16,
    PackedMovemaskU32x4,
    PackedMovemaskU64x2,
    PackedShiftLeftU32x4 {
        count: u8,
    },
    PackedShiftRightLogicalU32x4 {
        count: u8,
    },
    PackedShiftLeftI16x8 {
        count: u8,
    },
    PackedShiftRightLogicalI16x8 {
        count: u8,
    },
    PackedShiftLeftU64x2 {
        count: u8,
    },
    PackedShiftRightLogicalU64x2 {
        count: u8,
    },
    PackedShiftLeftBytesU8x16 {
        count: u8,
    },
    PackedShiftRightBytesU8x16 {
        count: u8,
    },
    PackedAlignRightBytesU8x16 {
        count: u8,
    },
    PackedShuffleU32x4 {
        control: u8,
    },
    PackedBitAndU32x4,
    PackedBitAndNotU32x4,
    PackedBitXorU32x4,
    PackedBitOrU32x4,
    PackedSubU8x16,
    PackedMinU8x16,
    PackedMaxU8x16,
    PackedCmpEqU32x4,
    PackedCmpGtI32x4,
    PackedDivF32x4,
    PackedAddF64x2,
    PackedSubF64x2,
    PackedMulF64x2,
    PackedDivF64x2,
    PackedMinF32x4,
    PackedMaxF32x4,
    PackedMinF64x2,
    PackedMaxF64x2,
    PackedNegF32x4,
    PackedBitSelectF32x4,
    PackedCmpEqF32x4,
    PackedCmpLtF32x4,
    PackedCmpLeF32x4,
    PackedCmpEqF64x2,
    PackedCmpLtF64x2,
    PackedCmpLeF64x2,
    PackedMulHighI16x8,
    PackedMulHighRoundScaleI16x8,
    PackedAddU64x2,
    PackedSubU64x2,
    PackedMaxI16x8,
    PackedCmpEqI16x8,
    PackedSaturatingAddU8x16,
    PackedSaturatingSubU8x16,
    PackedSaturatingAddI8x16,
    PackedSaturatingSubI8x16,
    PackedSaturatingAddI16x8,
    PackedSaturatingSubI16x8,
    PackedSaturatingAddU16x8,
    PackedSaturatingSubU16x8,
    PackedMinI8x16,
    PackedMaxI8x16,
    PackedMinU16x8,
    PackedMaxU16x8,
    PackedMinI32x4,
    PackedMaxI32x4,
    PackedMinU32x4,
    PackedMaxU32x4,
    PackedAvgU8x16,
    PackedAvgU16x8,
    PackedMulHighU16x8,
    PackedMulAddWordsToI32x4,
    PackedMulAddBytesU8I8SatToI16x8,
    PackedCmpEqU64x2,
    PackedCmpGtI64x2,
    PackedAbsI16x8,
    PackedAbsI8x16,
    PackedAbsI32x4,
    PackedSqrtF32x4,
    PackedSqrtF64x2,
    PackedConvertI32x4ToF32x4,
    PackedConvertF32x4ToI32x4Saturating,
    PackedLoad128 {
        byte_offset: u32,
    },
    PackedStore128 {
        byte_offset: u32,
    },
    PackedStore128Streaming {
        byte_offset: u32,
    },
    PackedUdotAddU8x16ToU32x4,
    PackedSdotAddI8x16ToI32x4,
    PackedUsdotAddU8I8x16ToI32x4,
    PackedLoad64ZeroExtend {
        byte_offset: u32,
    },
    PackedStore64 {
        byte_offset: u32,
    },
    PackedLoad32ZeroExtend {
        byte_offset: u32,
    },
    PackedStore32 {
        byte_offset: u32,
    },
    PackedLoad32ZeroExtendIndexed,
    PackedLoad32ScaledIndexed {
        byte_offset: i32,
        scale: u8,
    },
    PackedStore32Indexed,
    PackedLoad64ZeroExtendIndexed {
        byte_offset: i32,
        scale: u8,
    },
    PackedLoad128Indexed {
        byte_offset: i32,
        scale: u8,
    },
    PackedStore128Indexed {
        byte_offset: i32,
        scale: u8,
    },
    PackedLoad256Indexed {
        byte_offset: i32,
        scale: u8,
    },
    PackedStore256Indexed {
        byte_offset: i32,
        scale: u8,
    },
    PackedStore64Indexed {
        byte_offset: i32,
        scale: u8,
    },
    PackedLoad128Pair {
        byte_offset: u32,
    },
    PackedStore128Pair {
        byte_offset: u32,
        streaming: bool,
    },
    PackedMaterializeZero,
    PackedFromGpr64ZeroExtend,
    PackedBroadcastGpr {
        lane_bytes: u8,
        half_width: bool,
    },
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
    MaterializeScalarFloatImmediate {
        format: semantic_vocabulary::IeeeFloatFormat,
        bits: u64,
    },
    PackedFromGpr64Pair,
    PackedAddI16x8Reg,
    PackedSubI16x8Reg,
    PackedShiftRightArithmeticI16x8Reg {
        count: u8,
    },
    PackedShuffleI16x8Reg {
        lanes: [u8; 8],
    },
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
    PackedShiftRightArithmeticI32x4Reg {
        count: u8,
    },
    PackedWidenI16x4ToI32x4Reg,
    PackedNarrowI32x4ToI16x4SaturatingReg,
    PackedNarrowI32x4ToI16x4WrappingReg,
    PackedSubI32x4Reg,
    PackedPackI32x4PairToI16x8SaturatingReg,
    PackedNarrowPairI16x8ToU8x16SaturatingReg,
    PackedWidenDupU8x4ToI16x8Reg,
    PackedRoundingShiftRightArithmeticI32x4Reg {
        count: u8,
    },
    PackedWidenLowI16x8ToI32x4Reg,
    PackedWidenHighI16x8ToI32x4Reg,
    PackedCmpEqU8x16Reg,
    PackedCmpGtI8x16Reg,
    PackedBitAndU8x16Reg,
    PackedVexShiftLeftU32x4Reg { count: u8 },
    PackedVexShiftRightArithmeticI32x4Reg { count: u8 },
    PackedShiftLeftU32x4Reg {
        count: u8,
    },
    PackedShiftRightLogicalU32x4Reg {
        count: u8,
    },
    PackedShiftLeftI16x8Reg {
        count: u8,
    },
    PackedShiftRightLogicalI16x8Reg {
        count: u8,
    },
    PackedShiftLeftU64x2Reg {
        count: u8,
    },
    PackedShiftRightLogicalU64x2Reg {
        count: u8,
    },
    PackedShiftLeftBytesU8x16Reg {
        count: u8,
    },
    PackedShiftRightBytesU8x16Reg {
        count: u8,
    },
    PackedAlignRightBytesU8x16Reg {
        count: u8,
    },
    PackedShuffleU32x4Reg {
        control: u8,
    },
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
    PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg {
        count: u8,
    },
    PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg {
        count: u8,
    },
    PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg {
        count: u8,
    },
    PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
        count: u8,
    },
    PackedCopy128Reg,
    VZeroUpper,
    PackedLoadInteger512 { lane_bytes: u8 },
    PackedStoreInteger512 { lane_bytes: u8 },
    PackedLoad512 { byte_offset: u32 },
    PackedLoad256 {
        byte_offset: u32,
    },
    PackedStore512 { byte_offset: u32 },
    PackedStore256 {
        byte_offset: u32,
    },
    /// `vpxor ymm, ymm, ymm`: zero-input 256-bit all-zero vector materialization.
    PackedMaterializeZero256,
    /// Zero a full ZMM register with VPXORD.
    PackedMaterializeZero512,
    /// `vmovq xmm, gpr` + `vpbroadcast{b,w,d,q} ymm, xmm`: broadcast a GPR lane
    /// (`lane_bytes` in `{1, 2, 4, 8}`) across all 32 bytes of a 256-bit vector.
    PackedBroadcastGpr256 {
        lane_bytes: u8,
    },
    /// `vpbroadcastq ymm, m64`: one eight-byte load repeated into all four quadwords.
    PackedBroadcastLoad64To256 {
        byte_offset: u32,
    },
    /// `vbroadcasti128 ymm, m128`: one sixteen-byte load repeated into both lanes.
    PackedBroadcastLoad128To256 {
        byte_offset: u32,
    },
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
    PackedSraI16x16Reg {
        count: u8,
    },
    PackedSraI32x8Reg {
        count: u8,
    },
    PackedSllI32x8Reg {
        count: u8,
    },
    PackedMinI32x8Reg,
    PackedMaxI32x8Reg,
    PackedSrlI32x8Reg {
        count: u8,
    },
    PackedPermuteVarI32x8Reg,
    PackedMinI16x16Reg,
    PackedMaxI16x16Reg,
    PackedSllI16x16Reg {
        count: u8,
    },
    PackedSrlI16x16Reg {
        count: u8,
    },
    PackedMinF32x8Reg,
    PackedMaxF32x8Reg,
    PackedConvertF32x8ToI32x8SaturatingReg,
    PackedConvertI32x8ToF32x8Reg,
    PackedCmpGtI16x16Reg,
    PackedCmpF32x8Reg {
        predicate: u8,
    },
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
    PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg {
        count: u8,
    },
    PackedCmpGeU16x8Reg,
    PackedCmpGtU16x8Reg,
    PackedSubHalvingU16x8Reg,
    PackedShiftLanesI16x8Reg,
    PackedShiftLanesU16x8Reg,
    /// Shift each halfword left by the unsigned low 64 bits of the count vector.
    /// Counts of 16 or more zero every lane.
    PackedShiftLeftUniformI16x8Reg,
    PackedVexShiftLeftUniformI16x8Reg,
    PackedSseBinary128Reg {
        operation: SseIntegerOp,
    },
    PackedSseUnary128Reg {
        operation: SseUnaryOp,
    },
    PackedSseMaterializeZero,
    PackedSadU8x32Reg,
    PackedAbsI8x32Reg,
    PackedAbsI16x16Reg,
    PackedAbsI32x8Reg,
    PackedMinU16x16Reg,
    PackedMaxU16x16Reg,
    PackedMinU32x8Reg,
    PackedMaxU32x8Reg,
    PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
        count: u8,
    },
    PackedAbsF32x4Reg,
    PackedAbsF64x2Reg,
    PackedNegF64x2Reg,
    PackedReduceIntReg {
        op: PackedIntReduceOp,
    },
    PackedReduceFloatReg {
        op: PackedFloatReduceOp,
    },
    PackedShuffleGeneralI16x8Reg {
        lanes: [u8; 8],
    },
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
    ScanByteSequence {
        predicate: terminal_psi::ByteSequencePredicate,
    },
    CompareByteSequences,
    LoadPacked {
        byte_offset: u32,
        width: PackedByteWidth,
    },
    StorePacked {
        byte_offset: u32,
        width: PackedByteWidth,
    },
    HostedExitProcessI32,
    HostedWriteByteI32 {
        slot: crate::LocalStorageSlotId,
    },
    Store {
        byte_offset: u32,
        byte_size: u8,
    },
    AddressOffset {
        byte_offset: u32,
    },
    ByteViewAddress,
    /// Add a left-shifted 64-bit register to a base register:
    /// `destination = base.wrapping_add(index << shift)`.
    /// On AArch64 (`shift` in `1..=63`) this encodes as `add Xd, Xn, Xm, lsl #shift`;
    /// on x86-64 (`shift` in `1..=3`) as `lea rDst, [rBase + rIdx * (1 << shift)]`.
    AddShiftedLeftI64 {
        shift: u8,
    },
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
    CompareMemI64 {
        byte_offset: i32,
        mem_on_left: bool,
    },
    CompareMemI64Immediate {
        immediate: IntegerValue,
        byte_offset: i32,
        byte_size: u8,
    },
    AddMemI64 {
        byte_offset: i32,
    },
    Load64 {
        byte_offset: u32,
    },
    Load64Pair {
        byte_offset: u32,
    },
    Store64Pair {
        byte_offset: u32,
    },
    Load8 {
        byte_offset: u32,
    },
    Load16 {
        byte_offset: u32,
    },
    Load32 {
        byte_offset: u32,
    },
    Store64 {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    Load8Frame {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    Load16Frame {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    Load32Frame {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    Load64Frame {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    Store8Frame {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    Store16Frame {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    Store32Frame {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    PackedLoad256Frame {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    PackedLoad512Frame {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    PackedLoad128Frame {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    PackedStore256Frame {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    PackedStore512Frame {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    PackedStore128Frame {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    PackedLoad128FramePair {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    PackedStore128FramePair {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    LoadFloat64Frame {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    StoreFloat64Frame {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    FrameAddress {
        slot: crate::FrameStorageSlotId,
        byte_offset: u32,
    },
    ImageAddress {
        reference: SelectedImageAddressReference,
    },
    CallUnit {
        target: SelectedCallTarget,
    },
    CompareI64Zero,
    CompareI64,
    CompareShiftedI64 { shift_kind: ShiftDirection, shift: u8 },
    CompareShiftedI32 { shift_kind: ShiftDirection, shift: u8 },
    TestShiftedI64 { shift_kind: ShiftDirection, shift: u8 },
    TestShiftedI32 { shift_kind: ShiftDirection, shift: u8 },
    CompareI64Immediate {
        immediate: IntegerValue,
    },
    ConditionalCompareI64 {
        condition: SelectI64Condition,
        nzcv: u8,
    },
    ConditionalCompareI64Immediate {
        immediate: u8,
        condition: SelectI64Condition,
        nzcv: u8,
    },
    MaterializeI64 {
        value: IntegerValue,
    },
    ExactDivideU64 {
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    ExactRemainderU64 {
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    WrappingRemainderI64 {
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    WrappingDivideI64 {
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    ExactDivideI64 {
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    ExactRemainderI64 {
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    MultiplyHighU64,
    MultiplyHighI64,
    SaturatingAdd {
        carrier: SaturatingCarrier,
    },
    SaturatingSubtract {
        carrier: SaturatingCarrier,
    },
    SaturatingDivide {
        carrier: SaturatingCarrier,
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    SaturatingRemainder {
        carrier: SaturatingCarrier,
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    SaturatingMultiply {
        carrier: SaturatingCarrier,
    },
    TrappingInteger {
        form: crate::TrappingForm,
    },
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
    Bmi2WrappingShiftI64 {
        direction: Bmi2ShiftDirection,
    },
    Bmi2ExactShiftI64 {
        direction: Bmi2ShiftDirection,
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    ExactShiftLeftI64 {
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    ExactShiftRightI64 {
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    ExactShiftRightU64 {
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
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
    ExactAddI64 {
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    ExactSubtractI64 {
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    ExactMultiplyI64 {
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    ExactAddI64Immediate {
        immediate: IntegerValue,
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    /// The multiplier is sign-extended to 64 bits by the instruction.
    ExactMultiplyI64Immediate {
        immediate: i32,
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    WrappingMultiplyI64Immediate {
        immediate: i32,
    },
    ExactSubtractI64Immediate {
        immediate: IntegerValue,
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    WrappingSubtractI64Immediate {
        immediate: IntegerValue,
    },
    ShiftLeftI64Immediate {
        shift: u8,
    },
    ShiftRightU64Immediate {
        shift: u8,
    },
    ShiftRightI64Immediate {
        shift: u8,
    },
    RotateRightI64Immediate {
        shift: u8,
    },
    RotateRightI32Immediate {
        shift: u8,
    },
    BitwiseAndI64Mask {
        width: u8,
    },
    ExtractBitsU64 {
        shift: u8,
        width: u8,
    },
    WrappingAddI64Immediate {
        offset: i32,
    },
    BitwiseAndI64Immediate {
        mask: u64,
    },
    BitwiseOrI64Immediate {
        mask: u64,
    },
    BitwiseXorI64Immediate {
        mask: u64,
    },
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
    ReturnAggregate {
        fragment_count: u8,
    },
    ReturnUnit,
    CallScalar {
        target: SelectedCallTarget,
    },
    NormalizedForeignCall {
        boundary: semantic_vocabulary::BoundaryMachineId,
        ordinal: u32,
    },
    CallAggregate {
        target: SelectedCallTarget,
    },
    MaterializeBooleanEqual,
    MaterializeBooleanNotEqual,
    MaterializeBooleanU64LessThan,
    MaterializeBooleanI64LessThan,
    MaterializeBooleanU64LessOrEqual,
    MaterializeBooleanI64LessOrEqual,
    SelectTransformedI64 {
        condition: SelectI64Condition,
        transform: SelectArmTransform,
    },
    SelectI64 {
        condition: SelectI64Condition,
    },
    SaveFloatingControl {
        slot: crate::LocalStorageSlotId,
    },
    RestoreFloatingControl {
        slot: crate::LocalStorageSlotId,
    },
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

#[macro_export]
#[rustfmt::skip]
macro_rules! dedicated_selected_forms {
    () => {
        $crate::SelectedInstructionKind::AccessorScalarAccess { .. }
            | $crate::SelectedInstructionKind::Float32ToBits
            | $crate::SelectedInstructionKind::Float64ToBits
            | $crate::SelectedInstructionKind::BitsToFloat32
            | $crate::SelectedInstructionKind::BitsToFloat64
            | $crate::SelectedInstructionKind::PackedAddI16x8
            | $crate::SelectedInstructionKind::PackedSubI16x8
            | $crate::SelectedInstructionKind::PackedShuffleI16x8 { .. }
            | $crate::SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. }
            | $crate::SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { .. }
            | $crate::SelectedInstructionKind::PackedWidenU8x8ToI16x8
            | $crate::SelectedInstructionKind::PackedNarrowI16x8ToU8x8Saturating
            | $crate::SelectedInstructionKind::PackedLoadI16x4ZeroExtend
            | $crate::SelectedInstructionKind::PackedWidenU8x4ToI16x8
            | $crate::SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating
            | $crate::SelectedInstructionKind::PackedAddU8x16
            | $crate::SelectedInstructionKind::PackedMinI16x8
            | $crate::SelectedInstructionKind::PackedCmpGtI16x8
            | $crate::SelectedInstructionKind::PackedBitAndI16x8
            | $crate::SelectedInstructionKind::PackedBitAndNotI16x8
            | $crate::SelectedInstructionKind::PackedAddU32x4
            | $crate::SelectedInstructionKind::PackedUdotU8x16ToU32x4
            | $crate::SelectedInstructionKind::PackedBitXorU64x2
            | $crate::SelectedInstructionKind::PackedClmulStepU64x2
            | $crate::SelectedInstructionKind::PackedAesEncryptRound
            | $crate::SelectedInstructionKind::PackedAesEncryptLastRound
            | $crate::SelectedInstructionKind::PackedAesDecryptRound
            | $crate::SelectedInstructionKind::PackedAesDecryptLastRound
            | $crate::SelectedInstructionKind::PackedSha256Message1
            | $crate::SelectedInstructionKind::PackedSha256Message2
            | $crate::SelectedInstructionKind::PackedAddF32x4
            | $crate::SelectedInstructionKind::PackedIntegerBinary512 { .. }
            | $crate::SelectedInstructionKind::PackedIntegerUnary512 { .. }
            | $crate::SelectedInstructionKind::PackedInsertHigh256Of512Reg
            | $crate::SelectedInstructionKind::PackedExtract256Of512Reg { .. }
            | $crate::SelectedInstructionKind::PackedWidenU8x32ToI16x32Reg
            | $crate::SelectedInstructionKind::PackedBroadcastGpr512 { .. }
            | $crate::SelectedInstructionKind::PackedAddF32x16
            | $crate::SelectedInstructionKind::PackedSubF32x4
            | $crate::SelectedInstructionKind::PackedMulF32x4
            | $crate::SelectedInstructionKind::PackedMulF32x16
            | $crate::SelectedInstructionKind::PackedFmaF32x4
            | $crate::SelectedInstructionKind::PackedUsdotAddU8I8x64ToI32x16
            | $crate::SelectedInstructionKind::Vpternlogd128 { .. }
            | $crate::SelectedInstructionKind::Vpternlogd256 { .. }
            | $crate::SelectedInstructionKind::Vpternlogd512 { .. }
            | $crate::SelectedInstructionKind::PackedFmaF32x16
            | $crate::SelectedInstructionKind::PackedSha256Rounds2
            | $crate::SelectedInstructionKind::PackedFmaF64x2
            | $crate::SelectedInstructionKind::PackedTableLookup2U8x16
            | $crate::SelectedInstructionKind::PackedAbsDiffI16x8
            | $crate::SelectedInstructionKind::PackedMulI16x8
            | $crate::SelectedInstructionKind::PackedTblU8x16
            | $crate::SelectedInstructionKind::PackedBitOrU8x16
            | $crate::SelectedInstructionKind::PackedCmpEqU8x16
            | $crate::SelectedInstructionKind::PackedCmpGtI8x16
            | $crate::SelectedInstructionKind::PackedBitAndU8x16
            | $crate::SelectedInstructionKind::PackedMovemaskU8x16
            | $crate::SelectedInstructionKind::PackedMovemaskU32x4
            | $crate::SelectedInstructionKind::PackedMovemaskU64x2
            | $crate::SelectedInstructionKind::PackedShiftLeftU32x4 { .. }
            | $crate::SelectedInstructionKind::PackedShiftRightLogicalU32x4 { .. }
            | $crate::SelectedInstructionKind::PackedShiftLeftI16x8 { .. }
            | $crate::SelectedInstructionKind::PackedShiftRightLogicalI16x8 { .. }
            | $crate::SelectedInstructionKind::PackedShiftLeftU64x2 { .. }
            | $crate::SelectedInstructionKind::PackedShiftRightLogicalU64x2 { .. }
            | $crate::SelectedInstructionKind::PackedShiftLeftBytesU8x16 { .. }
            | $crate::SelectedInstructionKind::PackedShiftRightBytesU8x16 { .. }
            | $crate::SelectedInstructionKind::PackedShuffleU32x4 { .. }
            | $crate::SelectedInstructionKind::PackedAlignRightBytesU8x16 { .. }
            | $crate::SelectedInstructionKind::PackedBitAndU32x4
            | $crate::SelectedInstructionKind::PackedBitAndNotU32x4
            | $crate::SelectedInstructionKind::PackedBitXorU32x4
            | $crate::SelectedInstructionKind::PackedBitOrU32x4
            | $crate::SelectedInstructionKind::PackedSubU8x16
            | $crate::SelectedInstructionKind::PackedMinU8x16
            | $crate::SelectedInstructionKind::PackedMaxU8x16
            | $crate::SelectedInstructionKind::PackedCmpEqU32x4
            | $crate::SelectedInstructionKind::PackedCmpGtI32x4
            | $crate::SelectedInstructionKind::PackedDivF32x4
            | $crate::SelectedInstructionKind::PackedAddF64x2
            | $crate::SelectedInstructionKind::PackedSubF64x2
            | $crate::SelectedInstructionKind::PackedMulF64x2
            | $crate::SelectedInstructionKind::PackedDivF64x2
            | $crate::SelectedInstructionKind::PackedMinF32x4
            | $crate::SelectedInstructionKind::PackedMaxF32x4
            | $crate::SelectedInstructionKind::PackedMinF64x2
            | $crate::SelectedInstructionKind::PackedMaxF64x2
            | $crate::SelectedInstructionKind::PackedNegF32x4
            | $crate::SelectedInstructionKind::PackedBitSelectF32x4
            | $crate::SelectedInstructionKind::PackedCmpEqF32x4
            | $crate::SelectedInstructionKind::PackedCmpLtF32x4
            | $crate::SelectedInstructionKind::PackedCmpLeF32x4
            | $crate::SelectedInstructionKind::PackedCmpEqF64x2
            | $crate::SelectedInstructionKind::PackedCmpLtF64x2
            | $crate::SelectedInstructionKind::PackedCmpLeF64x2
            | $crate::SelectedInstructionKind::PackedMulHighI16x8
            | $crate::SelectedInstructionKind::PackedMulHighRoundScaleI16x8
            | $crate::SelectedInstructionKind::PackedAddU64x2
            | $crate::SelectedInstructionKind::PackedSubU64x2
            | $crate::SelectedInstructionKind::PackedMaxI16x8
            | $crate::SelectedInstructionKind::PackedCmpEqI16x8
            | $crate::SelectedInstructionKind::PackedSaturatingAddU8x16
            | $crate::SelectedInstructionKind::PackedSaturatingSubU8x16
            | $crate::SelectedInstructionKind::PackedSaturatingAddI8x16
            | $crate::SelectedInstructionKind::PackedSaturatingSubI8x16
            | $crate::SelectedInstructionKind::PackedSaturatingAddI16x8
            | $crate::SelectedInstructionKind::PackedSaturatingSubI16x8
            | $crate::SelectedInstructionKind::PackedSaturatingAddU16x8
            | $crate::SelectedInstructionKind::PackedSaturatingSubU16x8
            | $crate::SelectedInstructionKind::PackedMinI8x16
            | $crate::SelectedInstructionKind::PackedMaxI8x16
            | $crate::SelectedInstructionKind::PackedMinU16x8
            | $crate::SelectedInstructionKind::PackedMaxU16x8
            | $crate::SelectedInstructionKind::PackedMinI32x4
            | $crate::SelectedInstructionKind::PackedMaxI32x4
            | $crate::SelectedInstructionKind::PackedMinU32x4
            | $crate::SelectedInstructionKind::PackedMaxU32x4
            | $crate::SelectedInstructionKind::PackedAvgU8x16
            | $crate::SelectedInstructionKind::PackedAvgU16x8
            | $crate::SelectedInstructionKind::PackedMulHighU16x8
            | $crate::SelectedInstructionKind::PackedMulAddWordsToI32x4
            | $crate::SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8
            | $crate::SelectedInstructionKind::PackedCmpEqU64x2
            | $crate::SelectedInstructionKind::PackedCmpGtI64x2
            | $crate::SelectedInstructionKind::PackedMulI32x4
            | $crate::SelectedInstructionKind::PackedShiftRightArithmeticI32x4 { .. }
            | $crate::SelectedInstructionKind::PackedWidenI16x4ToI32x4
            | $crate::SelectedInstructionKind::PackedNarrowI32x4ToI16x4Saturating
            | $crate::SelectedInstructionKind::PackedSubI32x4
            | $crate::SelectedInstructionKind::PackedPackI32x4PairToI16x8Saturating
            | $crate::SelectedInstructionKind::PackedDeinterleave3U8x16
            | $crate::SelectedInstructionKind::PackedInterleave3U8x16
            | $crate::SelectedInstructionKind::PackedDeinterleave4U8x16
            | $crate::SelectedInstructionKind::PackedInterleave4U8x16
            | $crate::SelectedInstructionKind::PackedInterleave4U8x8
            | $crate::SelectedInstructionKind::PackedConcatU8x8
            | $crate::SelectedInstructionKind::PackedWidenAddU8x8ToI16x8
            | $crate::SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8
            | $crate::SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8
            | $crate::SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating
            | $crate::SelectedInstructionKind::PackedWidenDupU8x4ToI16x8
            | $crate::SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4 { .. }
            | $crate::SelectedInstructionKind::PackedWidenLowI16x8ToI32x4
            | $crate::SelectedInstructionKind::PackedWidenHighI16x8ToI32x4
            | $crate::SelectedInstructionKind::PackedAbsI16x8
            | $crate::SelectedInstructionKind::PackedAbsI8x16
            | $crate::SelectedInstructionKind::PackedAbsI32x4
            | $crate::SelectedInstructionKind::PackedSqrtF32x4
            | $crate::SelectedInstructionKind::PackedSqrtF64x2
            | $crate::SelectedInstructionKind::PackedConvertI32x4ToF32x4
            | $crate::SelectedInstructionKind::PackedConvertF32x4ToI32x4Saturating
            | $crate::SelectedInstructionKind::PackedLoad128 { .. }
            | $crate::SelectedInstructionKind::PackedStore128 { .. }
            | $crate::SelectedInstructionKind::PackedStore128Streaming { .. }
            | $crate::SelectedInstructionKind::PackedUdotAddU8x16ToU32x4
            | $crate::SelectedInstructionKind::PackedSdotAddI8x16ToI32x4
            | $crate::SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4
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
            | $crate::SelectedInstructionKind::PackedFromGpr64Pair
            | $crate::SelectedInstructionKind::PackedAddI16x8Reg
            | $crate::SelectedInstructionKind::PackedSubI16x8Reg
            | $crate::SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedShuffleI16x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg
            | $crate::SelectedInstructionKind::PackedWidenHighU8x16ToI16x8Reg
            | $crate::SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg
            | $crate::SelectedInstructionKind::PackedAddU8x16Reg
            | $crate::SelectedInstructionKind::PackedMinI16x8Reg
            | $crate::SelectedInstructionKind::PackedCmpGtI16x8Reg
            | $crate::SelectedInstructionKind::PackedBitAndI16x8Reg
            | $crate::SelectedInstructionKind::PackedBitAndNotI16x8Reg
            | $crate::SelectedInstructionKind::PackedAddU32x4Reg
            | $crate::SelectedInstructionKind::PackedUdotU8x16ToU32x4Reg
            | $crate::SelectedInstructionKind::PackedBitXorU64x2Reg
            | $crate::SelectedInstructionKind::PackedClmulStepU64x2Reg
            | $crate::SelectedInstructionKind::PackedClmulXorU64x2Reg
            | $crate::SelectedInstructionKind::PackedAddF32x4Reg
            | $crate::SelectedInstructionKind::ScalarFloatBinaryReg { .. }
            | $crate::SelectedInstructionKind::ScalarFloatUnaryReg { .. }
            | $crate::SelectedInstructionKind::ScalarFloatCompareReg { .. }
            | $crate::SelectedInstructionKind::CopyFloat64
            | $crate::SelectedInstructionKind::ScalarFloatCompareFlags { .. }
            | $crate::SelectedInstructionKind::SelectTransformedI64 { .. }
            | $crate::SelectedInstructionKind::SelectI64 { .. }
            | $crate::SelectedInstructionKind::PackedSubF32x4Reg
            | $crate::SelectedInstructionKind::PackedMulF32x4Reg
            | $crate::SelectedInstructionKind::PackedFmaF32x4Reg
            | $crate::SelectedInstructionKind::PackedFmaF64x2Reg
            | $crate::SelectedInstructionKind::PackedTableLookup2U8x16Reg
            | $crate::SelectedInstructionKind::PackedAbsDiffI16x8Reg
            | $crate::SelectedInstructionKind::PackedDifferenceReg { .. }
            | $crate::SelectedInstructionKind::PackedBitSelectI16x8Reg
            | $crate::SelectedInstructionKind::PackedMulI16x8Reg
            | $crate::SelectedInstructionKind::PackedTblU8x16Reg
            | $crate::SelectedInstructionKind::PackedSanitizeTblIndicesU8x16Reg
            | $crate::SelectedInstructionKind::PackedTblU8x16RawReg
            | $crate::SelectedInstructionKind::PackedBitOrU8x16Reg
            | $crate::SelectedInstructionKind::PackedCmpEqU8x16Reg
            | $crate::SelectedInstructionKind::PackedCmpGtI8x16Reg
            | $crate::SelectedInstructionKind::PackedBitAndU8x16Reg
            | $crate::SelectedInstructionKind::PackedShiftLeftU32x4Reg { .. }
            | $crate::SelectedInstructionKind::PackedVexShiftLeftU32x4Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftRightLogicalU32x4Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftLeftI16x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftRightLogicalI16x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftLeftU64x2Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftRightLogicalU64x2Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftLeftBytesU8x16Reg { .. }
            | $crate::SelectedInstructionKind::PackedShiftRightBytesU8x16Reg { .. }
            | $crate::SelectedInstructionKind::PackedShuffleU32x4Reg { .. }
            | $crate::SelectedInstructionKind::PackedAlignRightBytesU8x16Reg { .. }
            | $crate::SelectedInstructionKind::PackedBitAndU32x4Reg
            | $crate::SelectedInstructionKind::PackedBitAndNotU32x4Reg
            | $crate::SelectedInstructionKind::PackedBitXorU32x4Reg
            | $crate::SelectedInstructionKind::PackedBitOrU32x4Reg
            | $crate::SelectedInstructionKind::PackedSubU8x16Reg
            | $crate::SelectedInstructionKind::PackedMinU8x16Reg
            | $crate::SelectedInstructionKind::PackedMaxU8x16Reg
            | $crate::SelectedInstructionKind::PackedCmpEqU32x4Reg
            | $crate::SelectedInstructionKind::PackedCmpGtI32x4Reg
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
            | $crate::SelectedInstructionKind::PackedMulI32x4Reg
            | $crate::SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { .. }
            | $crate::SelectedInstructionKind::PackedVexShiftRightArithmeticI32x4Reg { .. }
            | $crate::SelectedInstructionKind::PackedWidenI16x4ToI32x4Reg
            | $crate::SelectedInstructionKind::PackedNarrowI32x4ToI16x4SaturatingReg
            | $crate::SelectedInstructionKind::PackedNarrowI32x4ToI16x4WrappingReg
            | $crate::SelectedInstructionKind::PackedSubI32x4Reg
            | $crate::SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg
            | $crate::SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
            | $crate::SelectedInstructionKind::PackedWidenDupU8x4ToI16x8Reg
            | $crate::SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
            | $crate::SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg
            | $crate::SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg
            | $crate::SelectedInstructionKind::PackedAbsI16x8Reg
            | $crate::SelectedInstructionKind::PackedAbsI8x16Reg
            | $crate::SelectedInstructionKind::PackedAbsI32x4Reg
            | $crate::SelectedInstructionKind::PackedSqrtF32x4Reg
            | $crate::SelectedInstructionKind::PackedSqrtF64x2Reg
            | $crate::SelectedInstructionKind::PackedConvertI32x4ToF32x4Reg
            | $crate::SelectedInstructionKind::PackedConvertF16x4ToF32x4Reg
            | $crate::SelectedInstructionKind::PackedConvertF32x4ToF16x4Reg
            | $crate::SelectedInstructionKind::PackedConvertF32x4ToI32x4SaturatingReg
            | $crate::SelectedInstructionKind::PackedMulAddI32x4Reg
            | $crate::SelectedInstructionKind::PackedMulSubI32x4Reg
            | $crate::SelectedInstructionKind::PackedMulAddI16x8Reg
            | $crate::SelectedInstructionKind::PackedMulSubI16x8Reg
            | $crate::SelectedInstructionKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg {
                ..
            }
            | $crate::SelectedInstructionKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg {
                ..
            }
            | $crate::SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg {
                ..
            }
            | $crate::SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                ..
            }
            | $crate::SelectedInstructionKind::PackedCopy128Reg
            | $crate::SelectedInstructionKind::Float64ToVector128
            | $crate::SelectedInstructionKind::Vector128ToFloat64
            | $crate::SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
            | $crate::SelectedInstructionKind::VZeroUpper
            | $crate::SelectedInstructionKind::PackedLoad512 { .. } | $crate::SelectedInstructionKind::PackedLoadInteger512 { .. }
            | $crate::SelectedInstructionKind::PackedLoad256 { .. }
            | $crate::SelectedInstructionKind::PackedStore512 { .. } | $crate::SelectedInstructionKind::PackedStoreInteger512 { .. }
            | $crate::SelectedInstructionKind::PackedStore256 { .. }
            | $crate::SelectedInstructionKind::PackedMaterializeZero256
            | $crate::SelectedInstructionKind::PackedMaterializeZero512
            | $crate::SelectedInstructionKind::PackedBroadcastGpr256 { .. }
            | $crate::SelectedInstructionKind::PackedBroadcastLoad64To256 { .. }
            | $crate::SelectedInstructionKind::PackedBroadcastLoad128To256 { .. }
            | $crate::SelectedInstructionKind::PackedCopy512Reg
            | $crate::SelectedInstructionKind::PackedCopy256Reg
            | $crate::SelectedInstructionKind::PackedSplatF32x8Reg
            | $crate::SelectedInstructionKind::PackedAddF32x8Reg
            | $crate::SelectedInstructionKind::PackedSubF32x8Reg
            | $crate::SelectedInstructionKind::PackedMulF32x8Reg
            | $crate::SelectedInstructionKind::PackedFmaF32x8Reg
            | $crate::SelectedInstructionKind::PackedSdotAddI8x32ToI32x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedUsdotAddU8I8x32ToI32x8Reg
            | $crate::SelectedInstructionKind::PackedAvxVnniDotAddU8I8x32Reg { .. }
            | $crate::SelectedInstructionKind::PackedConvertF16x8ToF32x8Reg
            | $crate::SelectedInstructionKind::PackedConvertF32x8ToF16x8Reg
            | $crate::SelectedInstructionKind::PackedHsumF32x8ToF32Reg
            | $crate::SelectedInstructionKind::PackedAddI16x16Reg
            | $crate::SelectedInstructionKind::PackedSubI16x16Reg
            | $crate::SelectedInstructionKind::PackedMaddI16x16ToI32x8Reg
            | $crate::SelectedInstructionKind::PackedAddI32x8Reg
            | $crate::SelectedInstructionKind::PackedSubI32x8Reg
            | $crate::SelectedInstructionKind::PackedMulI32x8Reg
            | $crate::SelectedInstructionKind::PackedPackI32x8ToI16x16Reg
            | $crate::SelectedInstructionKind::PackedNarrowI16x16ToU8x32Reg
            | $crate::SelectedInstructionKind::PackedSraI16x16Reg { .. }
            | $crate::SelectedInstructionKind::PackedSraI32x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedSllI32x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedMinI32x8Reg
            | $crate::SelectedInstructionKind::PackedMaxI32x8Reg
            | $crate::SelectedInstructionKind::PackedSrlI32x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedPermuteVarI32x8Reg
            | $crate::SelectedInstructionKind::PackedMinI16x16Reg
            | $crate::SelectedInstructionKind::PackedMaxI16x16Reg
            | $crate::SelectedInstructionKind::PackedSllI16x16Reg { .. }
            | $crate::SelectedInstructionKind::PackedSrlI16x16Reg { .. }
            | $crate::SelectedInstructionKind::PackedMinF32x8Reg
            | $crate::SelectedInstructionKind::PackedMaxF32x8Reg
            | $crate::SelectedInstructionKind::PackedConvertF32x8ToI32x8SaturatingReg
            | $crate::SelectedInstructionKind::PackedConvertI32x8ToF32x8Reg
            | $crate::SelectedInstructionKind::PackedCmpGtI16x16Reg
            | $crate::SelectedInstructionKind::PackedCmpF32x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedAndNotU8x32Reg
            | $crate::SelectedInstructionKind::PackedAbsDiffI16x16Reg
            | $crate::SelectedInstructionKind::PackedWidenU8x16ToI16x16Reg
            | $crate::SelectedInstructionKind::PackedWidenI16x8ToI32x8Reg
            | $crate::SelectedInstructionKind::PackedAddU8x32Reg
            | $crate::SelectedInstructionKind::PackedSubU8x32Reg
            | $crate::SelectedInstructionKind::PackedSaturatingAddU8x32Reg
            | $crate::SelectedInstructionKind::PackedSaturatingSubU8x32Reg
            | $crate::SelectedInstructionKind::PackedSaturatingAddI16x16Reg
            | $crate::SelectedInstructionKind::PackedSaturatingSubI16x16Reg
            | $crate::SelectedInstructionKind::PackedXorU8x32Reg
            | $crate::SelectedInstructionKind::PackedAndU8x32Reg
            | $crate::SelectedInstructionKind::PackedOrU8x32Reg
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
            | $crate::SelectedInstructionKind::PackedShuffleBytesU8x32Reg
            | $crate::SelectedInstructionKind::PackedMaxU8x32Reg
            | $crate::SelectedInstructionKind::PackedEqualU8x32Reg
            | $crate::SelectedInstructionKind::PackedUnpackLowWordsI16x16Reg
            | $crate::SelectedInstructionKind::PackedUnpackHighWordsI16x16Reg
            | $crate::SelectedInstructionKind::PackedPackInLanesI32x8ToI16x16Reg
            | $crate::SelectedInstructionKind::PackedUnpackLowDoublewordsI16x16Reg
            | $crate::SelectedInstructionKind::PackedUnpackHighDoublewordsI16x16Reg
            | $crate::SelectedInstructionKind::PackedUnpackLowQuadwordsI16x16Reg
            | $crate::SelectedInstructionKind::PackedUnpackHighQuadwordsI16x16Reg
            | $crate::SelectedInstructionKind::PackedNarrowPairInLanesI16x16ToU8x32Reg
            | $crate::SelectedInstructionKind::PackedBlendHalvesI256Reg
            | $crate::SelectedInstructionKind::PackedInsertHigh128Of256Reg
            | $crate::SelectedInstructionKind::PackedExtractLow128Of256Reg
            | $crate::SelectedInstructionKind::PackedExtractHigh128Of256Reg
            | $crate::SelectedInstructionKind::PackedWidenLowInLanesU8x32Reg
            | $crate::SelectedInstructionKind::PackedWidenHighInLanesU8x32Reg
            | $crate::SelectedInstructionKind::PackedMulI16x16Reg
            | $crate::SelectedInstructionKind::PackedMulHighI16x16Reg
            | $crate::SelectedInstructionKind::PackedMulHighRoundScaleI16x16Reg
            | $crate::SelectedInstructionKind::PackedMulHighRoundScaleI16x16RawReg
            | $crate::SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x16Reg
            | $crate::SelectedInstructionKind::PackedAlignRightBytesU8x32Reg { .. }
            | $crate::SelectedInstructionKind::PackedPermute2x128I16x16Reg { .. }
            | $crate::SelectedInstructionKind::PackedWidenU8x8ToI32x8Reg
            | $crate::SelectedInstructionKind::PackedUnpackLowBytesU8x32Reg
            | $crate::SelectedInstructionKind::PackedUnpackHighBytesU8x32Reg
            | $crate::SelectedInstructionKind::PackedUnpackLowBytesU8x16Reg
            | $crate::SelectedInstructionKind::PackedUnpackHighBytesU8x16Reg
            | $crate::SelectedInstructionKind::PackedConcatU8x8Reg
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
            | $crate::SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg
            | $crate::SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg
            | $crate::SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4Reg
            | $crate::SelectedInstructionKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
            | $crate::SelectedInstructionKind::PackedCmpGeU16x8Reg
            | $crate::SelectedInstructionKind::PackedCmpGtU16x8Reg
            | $crate::SelectedInstructionKind::PackedSubHalvingU16x8Reg
            | $crate::SelectedInstructionKind::PackedShiftLanesI16x8Reg
            | $crate::SelectedInstructionKind::PackedShiftLanesU16x8Reg
            | $crate::SelectedInstructionKind::PackedShiftLeftUniformI16x8Reg
            | $crate::SelectedInstructionKind::PackedVexShiftLeftUniformI16x8Reg
            | $crate::SelectedInstructionKind::PackedSseBinary128Reg { .. }
            | $crate::SelectedInstructionKind::PackedSseUnary128Reg { .. }
            | $crate::SelectedInstructionKind::PackedSseMaterializeZero
            | $crate::SelectedInstructionKind::PackedSadU8x32Reg
            | $crate::SelectedInstructionKind::PackedAbsI8x32Reg
            | $crate::SelectedInstructionKind::PackedAbsI16x16Reg
            | $crate::SelectedInstructionKind::PackedAbsI32x8Reg
            | $crate::SelectedInstructionKind::PackedMinU16x16Reg
            | $crate::SelectedInstructionKind::PackedMaxU16x16Reg
            | $crate::SelectedInstructionKind::PackedMinU32x8Reg
            | $crate::SelectedInstructionKind::PackedMaxU32x8Reg
            | $crate::SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | $crate::SelectedInstructionKind::PackedAbsF32x4Reg
            | $crate::SelectedInstructionKind::PackedAbsF64x2Reg
            | $crate::SelectedInstructionKind::PackedNegF64x2Reg
            | $crate::SelectedInstructionKind::PackedReduceIntReg { .. }
            | $crate::SelectedInstructionKind::PackedReduceFloatReg { .. }
            | $crate::SelectedInstructionKind::PackedShuffleGeneralI16x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs
            | $crate::SelectedInstructionKind::PackedInterleave3U8x16RegsToMem
            | $crate::SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs
            | $crate::SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
            | $crate::SelectedInstructionKind::PackedInterleave4U8x8RegsToMem
            | $crate::SelectedInstructionKind::CopyBytes
            | $crate::SelectedInstructionKind::VectorCopyBytes
            | $crate::SelectedInstructionKind::StreamingCopy
            | $crate::SelectedInstructionKind::ZeroBytes
            | $crate::SelectedInstructionKind::VectorZeroBytes
            | $crate::SelectedInstructionKind::ScanByteSequence { .. }
            | $crate::SelectedInstructionKind::LoadEncodedScalar
            | $crate::SelectedInstructionKind::StoreEncodedScalar
            | $crate::SelectedInstructionKind::CompareByteSequences
            | $crate::SelectedInstructionKind::Load8Indexed
            | $crate::SelectedInstructionKind::Load16Indexed
            | $crate::SelectedInstructionKind::Load32Indexed
            | $crate::SelectedInstructionKind::Load64Indexed
            | $crate::SelectedInstructionKind::LoadIndexed { .. }
            | $crate::SelectedInstructionKind::StoreIndexed { .. }
            | $crate::SelectedInstructionKind::CompareMemI64 { .. }
            | $crate::SelectedInstructionKind::CompareMemI64Immediate { .. }
            | $crate::SelectedInstructionKind::AddMemI64 { .. }
            | $crate::SelectedInstructionKind::Load8 { .. }
            | $crate::SelectedInstructionKind::Load16 { .. }
            | $crate::SelectedInstructionKind::Load32 { .. }
            | $crate::SelectedInstructionKind::Load64 { .. }
            | $crate::SelectedInstructionKind::Load64Pair { .. }
            | $crate::SelectedInstructionKind::Store64Pair { .. }
            | $crate::SelectedInstructionKind::LoadPacked { .. }
            | $crate::SelectedInstructionKind::StorePacked { .. }
            | $crate::SelectedInstructionKind::Store { .. }
            | $crate::SelectedInstructionKind::AddressOffset { .. }
            | $crate::SelectedInstructionKind::Store64 { .. }
            | $crate::SelectedInstructionKind::Load8Frame { .. }
            | $crate::SelectedInstructionKind::Load16Frame { .. }
            | $crate::SelectedInstructionKind::Load32Frame { .. }
            | $crate::SelectedInstructionKind::Load64Frame { .. }
            | $crate::SelectedInstructionKind::Store8Frame { .. }
            | $crate::SelectedInstructionKind::Store16Frame { .. }
            | $crate::SelectedInstructionKind::Store32Frame { .. }
            | $crate::SelectedInstructionKind::PackedLoad256Frame { .. }
            | $crate::SelectedInstructionKind::PackedLoad512Frame { .. }
            | $crate::SelectedInstructionKind::PackedLoad128Frame { .. }
            | $crate::SelectedInstructionKind::PackedStore256Frame { .. }
            | $crate::SelectedInstructionKind::PackedStore512Frame { .. }
            | $crate::SelectedInstructionKind::PackedStore128Frame { .. }
            | $crate::SelectedInstructionKind::PackedLoad128FramePair { .. }
            | $crate::SelectedInstructionKind::PackedStore128FramePair { .. }
            | $crate::SelectedInstructionKind::LoadFloat64Frame { .. }
            | $crate::SelectedInstructionKind::StoreFloat64Frame { .. }
            | $crate::SelectedInstructionKind::HostedExitProcessI32
            | $crate::SelectedInstructionKind::SaveFloatingControl { .. }
            | $crate::SelectedInstructionKind::RestoreFloatingControl { .. }
            | $crate::SelectedInstructionKind::HostedWriteByteI32 { .. }
            | $crate::SelectedInstructionKind::FrameAddress { .. }
            | $crate::SelectedInstructionKind::InvokeNoNormal { .. }
            | $crate::SelectedInstructionKind::TailCall { .. }
            | $crate::SelectedInstructionKind::CallUnit { .. }
            | $crate::SelectedInstructionKind::CallAggregate { .. }
            | $crate::SelectedInstructionKind::NormalizedForeignCall { .. }
            | $crate::SelectedInstructionKind::CallScalar { .. }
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
    match format {
        semantic_vocabulary::IeeeFloatFormat::Binary64 => {
            if (bits & 0x0000_ffff_ffff_ffff) != 0 {
                return None;
            }
            let exp = (bits >> 52) & 0x7ff;
            if !(0x3fc..=0x403).contains(&exp) {
                return None;
            }
            let sign_bit = ((bits >> 63) & 1) as u8;
            let inverted_exp_top = u8::from(exp < 0x400);
            let cd = (exp & 0x3) as u8;
            let efgh = ((bits >> 48) & 0xf) as u8;
            Some(Aarch64ScalarFloatImmediate::FmovImm8(
                (sign_bit << 7) | (inverted_exp_top << 6) | (cd << 4) | efgh,
            ))
        }
        semantic_vocabulary::IeeeFloatFormat::Binary32 => {
            if (bits >> 32) != 0 || (bits & 0x0007_ffff) != 0 {
                return None;
            }
            let exp = (bits >> 23) & 0xff;
            if !(0x7c..=0x83).contains(&exp) {
                return None;
            }
            let sign_bit = ((bits >> 31) & 1) as u8;
            let inverted_exp_top = u8::from(exp < 0x80);
            let cd = (exp & 0x3) as u8;
            let efgh = ((bits >> 19) & 0xf) as u8;
            Some(Aarch64ScalarFloatImmediate::FmovImm8(
                (sign_bit << 7) | (inverted_exp_top << 6) | (cd << 4) | efgh,
            ))
        }
    }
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
    let elem = value & elem_mask;
    if elem == 0 || elem == elem_mask {
        return None;
    }
    let ones = elem.count_ones();
    let (shift_right, rot) = if (elem & 1) == 0 {
        let tz = elem.trailing_zeros();
        (tz, elem >> tz)
    } else {
        let inv = (!elem) & elem_mask;
        let start = size - (inv.leading_zeros() - (64 - size));
        let start = if start == size { 0 } else { start };
        let rot = if start == 0 {
            elem
        } else {
            ((elem >> start) | (elem << (size - start))) & elem_mask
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
