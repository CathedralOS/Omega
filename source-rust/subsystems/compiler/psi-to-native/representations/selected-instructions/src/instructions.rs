/*
  Executable selected instruction forms (`SelectedInstruction`,
  `SelectedInstructionKind`) and closed domain form families (`AccessorScalarForm`,
  `FloatResultPolicyForm`, `IeeeFloatArithmeticForm`, `PackedByteWidth`).

  Each `SelectedInstruction` binds a dense `SelectedInstructionId`, a
  `SelectedInstructionKind`, a `RegisterConstraintKey`, explicit virtual-register
  `SelectedOperand` rows, implicit physical unit uses/defs/clobbers, and
  `SelectedInstructionProvenance`.
*/

use super::SaturatingCarrier;
use super::{MachineAlternativeFamily, MachineAlternativeKey};
use super::{SelectedInstructionId, SelectedInstructionProvenance, SelectedOperand};
use optimization_core::AcceptedObligationFactIdentity;
use register_model::{RegisterConstraintKey, RegisterUnitId};
use semantic_vocabulary::{IntegerValue, MachineId, ObligationId, OperationId, PlaceId};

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
    pub constraint: RegisterConstraintKey,
    pub operands: Vec<SelectedOperand>,
    pub implicit_uses: Vec<RegisterUnitId>,
    pub implicit_defs: Vec<RegisterUnitId>,
    pub clobbers: Vec<RegisterUnitId>,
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
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectedCallTarget {
    Machine(MachineId),
    Dynamic {
        interface: u32,
        slot: u32,
    },
    Callable {
        contract: semantic_vocabulary::CallableContractId,
    },
}

impl SelectedCallTarget {
    pub const fn from_native(target: target_vocabulary::NativeCallTarget) -> Self {
        match target {
            target_vocabulary::NativeCallTarget::Machine(machine) => Self::Machine(machine),
            target_vocabulary::NativeCallTarget::Dynamic {
                interface, slot, ..
            } => Self::Dynamic { interface, slot },
            target_vocabulary::NativeCallTarget::Callable { contract, .. } => {
                Self::Callable { contract }
            }
        }
    }

    pub const fn machine(self) -> Option<MachineId> {
        match self {
            Self::Machine(machine) => Some(machine),
            Self::Dynamic { .. } | Self::Callable { .. } => None,
        }
    }

    /// Both indirect carriers point at code-address cells. A machine descriptor
    /// has one target-owned cell; a legacy interface selects a cell by slot.
    pub const fn indirect_code_offset(self) -> Option<u64> {
        match self {
            Self::Machine(_) => None,
            Self::Dynamic { slot, .. } => Some(slot as u64 * 8),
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
    ImplementationTable {
        table: u32,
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
            Self::NativeCodeLayout { machine } => {
                bytes.push(2);
                crate::codec_bytes::push_encoded(bytes, machine.get().to_le_bytes());
            }
            Self::ImplementationTable { table } => {
                bytes.push(1);
                crate::codec_bytes::push_encoded(bytes, table.to_le_bytes());
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[rustfmt::skip]
pub enum SelectedInstructionKind {
    InvokeNoNormal {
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
        form: super::AccessorScalarForm,
        contract: [u8; 32],
        byte_offset: u32,
    },
    AtomicFence,
    AtomicAccess {
        form: super::AtomicForm,
    },
    NearestIeeeFloatArithmetic {
        form: super::IeeeFloatArithmeticForm,
    },
    FloatResultPolicy {
        form: super::FloatResultPolicyForm,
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
    PackedAbsI16x8,
    PackedLoad128 {
        byte_offset: u32,
    },
    PackedStore128 {
        byte_offset: u32,
    },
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
    PackedMaterializeZero,
    PackedFromGpr64ZeroExtend,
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
    PackedAbsI16x8Reg,
    CopyBytes,
    ZeroBytes,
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
    HostedReadByte {
        slot: crate::LocalStorageSlotId,
    },
    HostedWriteByteI32 {
        slot: super::LocalStorageSlotId,
    },
    Store {
        byte_offset: u32,
        byte_size: u8,
    },
    AddressOffset {
        byte_offset: u32,
    },
    ByteViewAddress,
    Load8Indexed,
    Load16Indexed,
    Load32Indexed,
    Load64Indexed,
    Load64 {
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
        slot: super::FrameStorageSlotId,
        byte_offset: u32,
    },
    FrameAddress {
        slot: super::FrameStorageSlotId,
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
    CompareI64Immediate {
        immediate: IntegerValue,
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
        form: super::TrappingForm,
    },
    WrappingAddI64,
    WrappingSubtractI64,
    WrappingMultiplyI64,
    CopyI64,
    BitwiseAndI64,
    BitwiseOrI64,
    BitwiseXorI64,
    BitwiseNotI64,
    WrappingShiftLeftI64,
    WrappingShiftRightI64,
    WrappingShiftRightU64,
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
    ExactSubtractI64Immediate {
        immediate: IntegerValue,
        obligation: ObligationId,
        accepted_fact: AcceptedObligationFactIdentity,
    },
    ConditionalBranchNonZero,
    ConditionalBranchU64LessThan,
    ConditionalBranchI64LessThan,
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
    MaterializeBooleanU64LessThan,
    MaterializeBooleanI64LessThan,
    MaterializeBooleanU64LessOrEqual,
    MaterializeBooleanI64LessOrEqual,
    SaveFloatingControl {
        slot: crate::LocalStorageSlotId,
    },
    RestoreFloatingControl {
        slot: crate::LocalStorageSlotId,
    },
}

impl SelectedInstructionKind {
    pub const fn from_wide_indexed_load_bytes(bytes: u8) -> Option<Self> {
        match bytes {
            2 => Some(Self::Load16Indexed),
            4 => Some(Self::Load32Indexed),
            8 => Some(Self::Load64Indexed),
            _ => None,
        }
    }

    pub const fn indexed_load_bytes(self) -> Option<u16> {
        match self {
            Self::Load8Indexed => Some(1),
            Self::Load16Indexed => Some(2),
            Self::Load32Indexed => Some(4),
            Self::Load64Indexed => Some(8),
            _ => None,
        }
    }

    pub const fn call_target(self) -> Option<SelectedCallTarget> {
        match self {
            Self::CallScalar { target }
            | Self::CallAggregate { target }
            | Self::CallUnit { target }
            | Self::InvokeNoNormal { target } => Some(target),
            _ => None,
        }
    }

    pub const fn machine_callee(self) -> Option<MachineId> {
        match self {
            Self::InvokeNoNormal {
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
        MachineAlternativeKey {
            family: match self {
                Self::InvokeNoNormal { .. } => MachineAlternativeFamily::InvokeNoNormal,
                Self::CallUnit { .. } => MachineAlternativeFamily::CallUnit,
                Self::CallAggregate { .. } => MachineAlternativeFamily::CallAggregate,
                Self::NormalizedForeignCall { .. } => {
                    MachineAlternativeFamily::NormalizedForeignCall
                }
                _ => MachineAlternativeFamily::CallScalar,
            },
            variant: 0,
        }
    }
}

#[macro_export]
macro_rules! layout_dependent_selected_transfers {
    () => {
        $crate::SelectedInstructionKind::ConditionalBranchNonZero
            | $crate::SelectedInstructionKind::ConditionalBranchU64LessThan
            | $crate::SelectedInstructionKind::ConditionalBranchI64LessThan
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
            | $crate::SelectedInstructionKind::PackedAbsI16x8
            | $crate::SelectedInstructionKind::PackedLoad128 { .. }
            | $crate::SelectedInstructionKind::PackedStore128 { .. }
            | $crate::SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
            | $crate::SelectedInstructionKind::PackedStore64 { .. }
            | $crate::SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
            | $crate::SelectedInstructionKind::PackedStore32 { .. }
            | $crate::SelectedInstructionKind::PackedMaterializeZero
            | $crate::SelectedInstructionKind::PackedFromGpr64ZeroExtend
            | $crate::SelectedInstructionKind::PackedFromGpr64Pair
            | $crate::SelectedInstructionKind::PackedAddI16x8Reg
            | $crate::SelectedInstructionKind::PackedSubI16x8Reg
            | $crate::SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedShuffleI16x8Reg { .. }
            | $crate::SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg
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
            | $crate::SelectedInstructionKind::PackedAbsI16x8Reg
            | $crate::SelectedInstructionKind::CopyBytes
            | $crate::SelectedInstructionKind::ZeroBytes
            | $crate::SelectedInstructionKind::ScanByteSequence { .. }
            | $crate::SelectedInstructionKind::LoadEncodedScalar
            | $crate::SelectedInstructionKind::StoreEncodedScalar
            | $crate::SelectedInstructionKind::CompareByteSequences
            | $crate::SelectedInstructionKind::Load8Indexed
            | $crate::SelectedInstructionKind::Load16Indexed
            | $crate::SelectedInstructionKind::Load32Indexed
            | $crate::SelectedInstructionKind::Load64Indexed
            | $crate::SelectedInstructionKind::Load8 { .. }
            | $crate::SelectedInstructionKind::Load16 { .. }
            | $crate::SelectedInstructionKind::Load32 { .. }
            | $crate::SelectedInstructionKind::Load64 { .. }
            | $crate::SelectedInstructionKind::LoadPacked { .. }
            | $crate::SelectedInstructionKind::StorePacked { .. }
            | $crate::SelectedInstructionKind::Store { .. }
            | $crate::SelectedInstructionKind::AddressOffset { .. }
            | $crate::SelectedInstructionKind::Store64 { .. }
            | $crate::SelectedInstructionKind::HostedExitProcessI32
            | $crate::SelectedInstructionKind::HostedReadByte { .. }
            | $crate::SelectedInstructionKind::SaveFloatingControl { .. }
            | $crate::SelectedInstructionKind::RestoreFloatingControl { .. }
            | $crate::SelectedInstructionKind::HostedWriteByteI32 { .. }
            | $crate::SelectedInstructionKind::FrameAddress { .. }
            | $crate::SelectedInstructionKind::InvokeNoNormal { .. }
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
            | $crate::SelectedInstructionKind::CallAggregate { $($fields)* }
            | $crate::SelectedInstructionKind::CallScalar { $($fields)* }
            | $crate::SelectedInstructionKind::CallUnit { $($fields)* }
    };
}

#[macro_export]
macro_rules! hosted_slot_quad_pattern {
    ($($fields:tt)*) => {
        $crate::SelectedInstructionKind::HostedReadByte { $($fields)* }
            | $crate::SelectedInstructionKind::HostedWriteByteI32 { $($fields)* }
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

mod accessor_scalar {
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct AccessorScalarForm {
        pub write: bool,
        pub bytes: u8,
    }
    impl AccessorScalarForm {
        pub const COUNT: usize = 8;
        pub const ALL: [Self; Self::COUNT] = [
            Self {
                write: false,
                bytes: 1,
            },
            Self {
                write: false,
                bytes: 2,
            },
            Self {
                write: false,
                bytes: 4,
            },
            Self {
                write: false,
                bytes: 8,
            },
            Self {
                write: true,
                bytes: 1,
            },
            Self {
                write: true,
                bytes: 2,
            },
            Self {
                write: true,
                bytes: 4,
            },
            Self {
                write: true,
                bytes: 8,
            },
        ];
        pub const FAMILY_TAG: u8 = 246;
        pub const fn ordinal(self) -> u8 {
            let width = match self.bytes {
                1 => 0,
                2 => 1,
                4 => 2,
                8 => 3,
                _ => return 255,
            };
            (if self.write { 4 } else { 0 }) + width
        }
        pub const fn from_machine_payload(payload: u8) -> Option<Self> {
            if (payload as usize) < Self::COUNT {
                Some(Self::ALL[payload as usize])
            } else {
                None
            }
        }
        pub const fn machine_tag(self) -> u8 {
            Self::FAMILY_TAG
        }
        pub const fn machine_payload(self) -> u8 {
            self.ordinal()
        }
        pub const fn ordinary_semantic(self) -> Option<crate::MachineSemanticKind> {
            use crate::MachineSemanticKind as Kind;
            if self.write {
                if matches!(self.bytes, 1 | 2 | 4 | 8) {
                    Some(Kind::Store)
                } else {
                    None
                }
            } else {
                match self.bytes {
                    1 => Some(Kind::Load8),
                    2 => Some(Kind::Load16),
                    4 => Some(Kind::Load32),
                    8 => Some(Kind::Load64),
                    _ => None,
                }
            }
        }
        pub const fn ordinary_kind(
            self,
            byte_offset: u32,
        ) -> Option<crate::SelectedInstructionKind> {
            use crate::SelectedInstructionKind as Kind;
            if self.write {
                Some(Kind::Store {
                    byte_offset,
                    byte_size: self.bytes,
                })
            } else {
                match self.bytes {
                    1 => Some(Kind::Load8 { byte_offset }),
                    2 => Some(Kind::Load16 { byte_offset }),
                    4 => Some(Kind::Load32 { byte_offset }),
                    8 => Some(Kind::Load64 { byte_offset }),
                    _ => None,
                }
            }
        }
    }
}
pub use accessor_scalar::AccessorScalarForm;

mod float_result_policy {

    use semantic_vocabulary::IeeeFloatFormat;

    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub enum FloatResultPolicyKind {
        Trapping,
        Saturating,
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct FloatResultPolicyForm {
        pub policy: FloatResultPolicyKind,
        pub format: IeeeFloatFormat,
    }

    impl FloatResultPolicyForm {
        pub const COUNT: usize = 4;
        pub const ALL: [Self; Self::COUNT] = {
            let policies = [
                FloatResultPolicyKind::Trapping,
                FloatResultPolicyKind::Saturating,
            ];
            let formats = [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64];
            let mut forms = [Self {
                policy: FloatResultPolicyKind::Trapping,
                format: IeeeFloatFormat::Binary32,
            }; Self::COUNT];
            let mut policy_index = 0;
            while policy_index < policies.len() {
                let mut format_index = 0;
                while format_index < formats.len() {
                    forms[policy_index * formats.len() + format_index] = Self {
                        policy: policies[policy_index],
                        format: formats[format_index],
                    };
                    format_index += 1;
                }
                policy_index += 1;
            }
            forms
        };

        pub const FAMILY_TAG: u8 = 231;

        pub const fn machine_tag(self) -> u8 {
            Self::FAMILY_TAG
        }

        pub const fn ordinal(self) -> u8 {
            let policy = match self.policy {
                FloatResultPolicyKind::Trapping => 0,
                FloatResultPolicyKind::Saturating => 3,
            };
            policy * 2
                + match self.format {
                    IeeeFloatFormat::Binary32 => 0,
                    IeeeFloatFormat::Binary64 => 1,
                }
        }

        pub const fn machine_payload(self) -> u8 {
            self.ordinal()
        }

        pub const fn from_machine_payload(payload: u8) -> Option<Self> {
            match payload {
                0 | 1 => Some(Self::ALL[payload as usize]),
                6 | 7 => Some(Self::ALL[payload as usize - 4]),
                _ => None,
            }
        }

        pub const fn is_binary32(self) -> bool {
            matches!(self.format, IeeeFloatFormat::Binary32)
        }

        pub const fn can_trap(self) -> bool {
            matches!(self.policy, FloatResultPolicyKind::Trapping)
        }

        pub const fn operand_count(self) -> usize {
            match self.policy {
                FloatResultPolicyKind::Trapping => 1,
                FloatResultPolicyKind::Saturating => 2,
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use crate::*;

        #[test]
        fn float_result_policy_forms_have_closed_stable_payloads() {
            assert!(FloatResultPolicyForm::ALL.is_sorted());
            for (payload, form) in [0, 1, 6, 7].into_iter().zip(FloatResultPolicyForm::ALL) {
                assert_eq!(form.machine_payload(), payload);
                assert_eq!(form.machine_tag(), 231);
                assert_eq!(
                    FloatResultPolicyForm::from_machine_payload(payload),
                    Some(form)
                );
                assert_eq!(form.is_binary32(), payload % 2 == 0);
                assert_eq!(form.can_trap(), payload < 2);
                assert_eq!(form.operand_count(), if payload < 2 { 1 } else { 2 });
            }
            for payload in (2..=5).chain(8..=u8::MAX) {
                assert_eq!(FloatResultPolicyForm::from_machine_payload(payload), None);
            }
        }
    }
}
pub use float_result_policy::{FloatResultPolicyForm, FloatResultPolicyKind};

mod ieee_float_arithmetic {

    use crate::MachineAlternativeFamily;
    use crate::SelectedInstructionKind;
    pub use semantic_vocabulary::IeeeFloatFormat;
    pub use target_vocabulary::{
        IeeeFloatArithmeticOperation, IeeeFloatBinaryOperation, IeeeFloatIntegerCarrier,
        IeeeFloatRoundingDirection, IeeeFloatToIntegerDomain,
    };

    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct IeeeFloatArithmeticForm {
        pub operation: IeeeFloatArithmeticOperation,
        pub format: IeeeFloatFormat,
    }

    impl IeeeFloatArithmeticForm {
        pub const COUNT: usize = IeeeFloatArithmeticOperation::ALL.len() * 2;
        pub const ALL: [Self; Self::COUNT] = {
            let formats = [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64];
            let mut forms = [Self {
                operation: IeeeFloatArithmeticOperation::Add,
                format: IeeeFloatFormat::Binary32,
            }; Self::COUNT];
            let mut operation = 0;
            while operation < IeeeFloatArithmeticOperation::ALL.len() {
                let mut format = 0;
                while format < formats.len() {
                    forms[operation * formats.len() + format] = Self {
                        operation: IeeeFloatArithmeticOperation::ALL[operation],
                        format: formats[format],
                    };
                    format += 1;
                }
                operation += 1;
            }
            forms
        };

        pub const fn ordinal(self) -> u8 {
            let operation = self.operation.ordinal();
            let format = match self.format {
                IeeeFloatFormat::Binary32 => 0,
                IeeeFloatFormat::Binary64 => 1,
            };
            operation * 2 + format
        }

        pub const FAMILY_TAG: u8 = 230;

        pub const fn machine_tag(self) -> u8 {
            Self::FAMILY_TAG
        }

        pub const fn machine_payload(self) -> u8 {
            self.ordinal()
        }

        pub const fn from_machine_payload(payload: u8) -> Option<Self> {
            if (payload as usize) < Self::COUNT {
                Some(Self::ALL[payload as usize])
            } else {
                None
            }
        }

        pub const fn is_binary32(self) -> bool {
            matches!(self.format, IeeeFloatFormat::Binary32)
        }

        pub const fn operand_count(self) -> usize {
            self.operation.operand_count()
        }
    }

    pub fn is_float_bit_transfer(kind: SelectedInstructionKind) -> bool {
        matches!(
            kind,
            SelectedInstructionKind::Float32ToBits
                | SelectedInstructionKind::Float64ToBits
                | SelectedInstructionKind::BitsToFloat32
                | SelectedInstructionKind::BitsToFloat64
        )
    }

    pub fn float_bit_transfer_properties(
        kind: SelectedInstructionKind,
    ) -> Option<(MachineAlternativeFamily, bool, bool)> {
        Some(match kind {
            SelectedInstructionKind::Float32ToBits => {
                (MachineAlternativeFamily::Float32ToBits, true, false)
            }
            SelectedInstructionKind::Float64ToBits => {
                (MachineAlternativeFamily::Float64ToBits, true, true)
            }
            SelectedInstructionKind::BitsToFloat32 => {
                (MachineAlternativeFamily::BitsToFloat32, false, false)
            }
            SelectedInstructionKind::BitsToFloat64 => {
                (MachineAlternativeFamily::BitsToFloat64, false, true)
            }
            _ => return None,
        })
    }

    pub fn ieee_float_arithmetic_is_trapping(form: IeeeFloatArithmeticForm) -> bool {
        matches!(
            form.operation,
            IeeeFloatArithmeticOperation::TruncateToInteger {
                domain: IeeeFloatToIntegerDomain::Trapping,
                ..
            }
        )
    }

    #[cfg(test)]
    mod tests {
        use crate::IeeeFloatArithmeticForm;

        #[test]
        fn forms_are_dense_distinct_and_round_trip_their_tags() {
            for (ordinal, form) in IeeeFloatArithmeticForm::ALL.into_iter().enumerate() {
                assert_eq!(usize::from(form.ordinal()), ordinal);
                assert_eq!(form.machine_tag(), IeeeFloatArithmeticForm::FAMILY_TAG);
                assert_eq!(
                    IeeeFloatArithmeticForm::from_machine_payload(form.machine_payload()),
                    Some(form)
                );
            }
            assert_eq!(
                IeeeFloatArithmeticForm::from_machine_payload(IeeeFloatArithmeticForm::COUNT as u8),
                None
            );
            assert_eq!(IeeeFloatArithmeticForm::ALL.len(), 146);
            for payload in 0_u8..88 {
                let form = IeeeFloatArithmeticForm::from_machine_payload(payload)
                    .expect("every pre-extension machine payload remains decodable");
                assert_eq!(form.machine_payload(), payload);
                assert_eq!(form.operation.ordinal(), payload / 2);
                assert_eq!(form.is_binary32(), payload % 2 == 0);
            }
            assert!(IeeeFloatArithmeticForm::ALL.is_sorted());
        }
    }
}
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

mod packed_byte_width {

    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub enum PackedByteWidth {
        Three,
        Five,
        Six,
        Seven,
    }

    impl PackedByteWidth {
        pub const fn byte_size(self) -> u8 {
            match self {
                Self::Three => 3,
                Self::Five => 5,
                Self::Six => 6,
                Self::Seven => 7,
            }
        }

        pub const fn from_byte_size(bytes: u8) -> Option<Self> {
            match bytes {
                3 => Some(Self::Three),
                5 => Some(Self::Five),
                6 => Some(Self::Six),
                7 => Some(Self::Seven),
                _ => None,
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use crate::PackedByteWidth;
        #[test]
        fn packed_widths_admit_only_exact_odd_fragments() {
            for raw in 0..=u8::MAX {
                let decoded = PackedByteWidth::from_byte_size(raw);
                assert_eq!(decoded.is_some(), matches!(raw, 3 | 5 | 6 | 7));
                if let Some(width) = decoded {
                    assert_eq!(width.byte_size(), raw);
                }
            }
        }
    }
}
pub use packed_byte_width::PackedByteWidth;
