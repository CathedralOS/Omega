// Exhaustive mapping from `OperationKind` to its static observation role so new operations cannot default to internal.

use semantic_vocabulary::{BoundaryMachineId, ServiceId, ValueId};
use terminal_psi::{OperationKind, TrappingIntegerOperation};

/// Exhaustive observation classification of every Terminal Psi operation.
pub(super) enum OperationObservation {
    Internal,
    Unsupported(&'static str),
    Boundary(BoundaryMachineId),
    PortWrite(ServiceId),
    TrappingInteger(TrappingIntegerOperation),
    TrappingNonFiniteFloat(ValueId),
}

// We intentionally omit a wildcard arm so adding a new `OperationKind` forces an
// explicit decision here. Hardware hint events (`CpuPause`, `CpuNop`, `PrefetchRead`) have no
// observable side effects and stay `Internal`, while all other `RegisterAccess`
// variants fail closed as `Unsupported`.
pub(super) fn classify_operation(kind: &OperationKind) -> OperationObservation {
    use OperationKind::*;
    match kind {
        BoundaryCall { boundary, .. } => OperationObservation::Boundary(*boundary),
        PortWrite { service, .. } => OperationObservation::PortWrite(*service),
        TrappingInteger { operation } => OperationObservation::TrappingInteger(*operation),
        FloatResultPolicy {
            policy: terminal_psi::FloatResultPolicy::Trapping { raw_result },
        } => OperationObservation::TrappingNonFiniteFloat(*raw_result),
        FloatResultPolicy {
            policy: terminal_psi::FloatResultPolicy::Saturating { .. },
        } => OperationObservation::Internal,
        ActivateTaskRegister { .. } => OperationObservation::Unsupported("ActivateTaskRegister"),
        AtomicAccess { .. } => OperationObservation::Unsupported("AtomicAccess"),
        AtomicFence { .. } => OperationObservation::Unsupported("AtomicFence"),
        EstablishAccessReference { .. } => {
            OperationObservation::Unsupported("EstablishAccessReference")
        }
        GlobalDescriptorTable { .. } => OperationObservation::Unsupported("GlobalDescriptorTable"),
        FxState { .. } => OperationObservation::Unsupported("FxState"),
        ReadSegmentSelector { .. } => OperationObservation::Unsupported("ReadSegmentSelector"),
        ReadTaskRegister { .. } => OperationObservation::Unsupported("ReadTaskRegister"),
        RegisterAccess {
            event:
                terminal_psi::RegisterAccessEvent::CpuPause
                | terminal_psi::RegisterAccessEvent::CpuNop
                | terminal_psi::RegisterAccessEvent::Aarch64ReadDit
                | terminal_psi::RegisterAccessEvent::Aarch64EnableDit
                | terminal_psi::RegisterAccessEvent::Aarch64RestoreDit { .. }
                | terminal_psi::RegisterAccessEvent::Aarch64SpeculationBarrier
                | terminal_psi::RegisterAccessEvent::PrefetchRead { .. },
            ..
        } => OperationObservation::Internal,
        RegisterAccess { .. } => OperationObservation::Unsupported("RegisterAccess"),
        ReloadSegmentDescriptors { .. } => {
            OperationObservation::Unsupported("ReloadSegmentDescriptors")
        }
        ScalarSelect { .. }
        | ScalarClassify { .. }
        | ScalarDeclassify { .. }
        | ReclassifyStorage { .. }
        | PackedIntegerUnary { .. }
        | PackedIntegerBinary { .. }
        | PackedIntegerTernary { .. }
        | PackedFloatUnary { .. }
        | PackedFloatBinary { .. }
        | PackedFloatTernary { .. }
        | ReadScalarApplication { .. }
        | EstablishNativeCodeLayout { .. }
        | MachineAddress { .. }
        | BorrowAt { .. }
        | UpgradeMutability { .. }
        | StorageAddress { .. }
        | StorageAlignment { .. }
        | FixedArrayLength { .. }
        | EstablishReference { .. }
        | ReleaseReference { .. }
        | EstablishScalarArray { .. }
        | EstablishActivationClaim { .. }
        | ReleaseActivationClaim { .. }
        | SplitActivationClaim { .. }
        | MergeActivationClaim { .. }
        | EstablishStructuralArray { .. }
        | EstablishZeroedStructural { .. }
        | EstablishStructuralLocal { .. }
        | EstablishPrimitiveLocal { .. }
        | PrimitiveScalarRead { .. }
        | StructuralByteSequenceFieldLength { .. }
        | StructuralByteSequenceFieldByteStore { .. }
        | WriteOnlyPrimitiveStore { .. }
        | ByteSequenceStore { .. }
        | StructuralByteSequenceFieldStore { .. }
        | StructuralByteViewFieldStore { .. }
        | StructuralByteSequenceFieldRead { .. }
        | StructuralScalarFieldStore { .. }
        | MoveStructuralField { .. }
        | StoreStructuralField { .. }
        | EstablishScalarCase { .. }
        | EstablishStructuralCase { .. }
        | StructuralCaseMembership { .. }
        | MoveStructuralValue { .. }
        | DecomposeStructuralValue { .. }
        | TransformContent { .. }
        | StructuralLeafCopy { .. }
        | StructuralCaseLeafCopy { .. }
        | EstablishByteSequenceConcatenation { .. }
        | EstablishByteSequenceLiteral { .. }
        | ByteSequenceLength { .. }
        | ByteSequenceRead { .. }
        | ByteSequenceWrite { .. }
        | ByteSequenceSubslice { .. }
        | ByteSequencePredicate { .. }
        | ByteSequenceEqual { .. }
        | EstablishElementView { .. }
        | EstablishMutableElementView { .. }
        | ElementViewLength { .. }
        | ElementViewRead { .. }
        | ElementViewSubslice { .. }
        | ElementViewFixedArray { .. }
        | ElementViewWrite { .. }
        | EstablishTrivialAffineLocal { .. }
        | EstablishRecord { .. }
        | SelectMachine { .. }
        | CallMachine { .. }
        | Call { .. }
        | CallUnit { .. }
        | CallStructuralScalar { .. }
        | CallStructural { .. }
        | CallStructuralWithScalarArguments { .. }
        | IntegerConstant { .. }
        | BooleanConstant { .. }
        | CpuSupports { .. }
        | IeeeFloatConstant { .. }
        | IeeeFloatCompare { .. }
        | ScalarRepresentationView { .. }
        | NearestIeeeFloatFusedMultiplyAdd { .. }
        | IntegerBitOp { .. }
        | ScalarStructuralField { .. }
        | BooleanNot { .. }
        | BooleanEqual { .. }
        | IntegerEqual { .. }
        | IntegerLessThan { .. }
        | IntegerLessOrEqual { .. }
        | IntegerBitwiseNot { .. }
        | IntegerWiden { .. }
        | IntegerExactCast { .. }
        | IntegerBitwiseAnd { .. }
        | IntegerBitwiseOr { .. }
        | IntegerBitwiseXor { .. }
        | WrappingIntegerShiftLeft { .. }
        | WrappingIntegerShiftRight { .. }
        | ExactIntegerShiftLeft { .. }
        | ExactIntegerShiftRight { .. }
        | ExactIntegerAdd { .. }
        | ExactIntegerSubtract { .. }
        | ExactIntegerMultiply { .. }
        | ExactIntegerDivide { .. }
        | ExactIntegerRemainder { .. }
        | WrappingIntegerDivide { .. }
        | WrappingIntegerRemainder { .. }
        | SaturatingIntegerDivide { .. }
        | SaturatingIntegerRemainder { .. }
        | WrappingIntegerAdd { .. }
        | SaturatingIntegerAdd { .. }
        | WrappingIntegerSubtract { .. }
        | SaturatingIntegerSubtract { .. }
        | WrappingIntegerMultiply { .. }
        | SaturatingIntegerMultiply { .. } => OperationObservation::Internal,
    }
}
