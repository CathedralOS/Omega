use semantic_vocabulary::{BoundaryMachineId, ServiceId, ValueId};
use terminal_psi::{OperationKind, TrappingIntegerOperation};

pub(super) enum Observation {
    Internal,
    Unsupported(&'static str),
    Boundary(BoundaryMachineId),
    PortWrite(ServiceId),
    Integer(TrappingIntegerOperation),
    NonFinite(ValueId),
}

// Every new operation needs an explicit decision about its observable effects.
pub(super) fn operation(kind: &OperationKind) -> Observation {
    use OperationKind::*;
    match kind {
        BoundaryCall { boundary, .. } => Observation::Boundary(*boundary),
        PortWrite { service, .. } => Observation::PortWrite(*service),
        TrappingInteger { operation } => Observation::Integer(*operation),
        FloatResultPolicy {
            policy: terminal_psi::FloatResultPolicy::Trapping { raw_result },
        } => Observation::NonFinite(*raw_result),
        FloatResultPolicy {
            policy: terminal_psi::FloatResultPolicy::Saturating { .. },
        } => Observation::Internal,
        ActivateTaskRegister { .. } => Observation::Unsupported("ActivateTaskRegister"),
        AtomicAccess { .. } => Observation::Unsupported("AtomicAccess"),
        AtomicFence { .. } => Observation::Unsupported("AtomicFence"),
        EstablishAccessReference { .. } => Observation::Unsupported("EstablishAccessReference"),
        GlobalDescriptorTable { .. } => Observation::Unsupported("GlobalDescriptorTable"),
        ReadSegmentSelector { .. } => Observation::Unsupported("ReadSegmentSelector"),
        ReadTaskRegister { .. } => Observation::Unsupported("ReadTaskRegister"),
        RegisterAccess { .. } => Observation::Unsupported("RegisterAccess"),
        ReloadSegmentDescriptors { .. } => Observation::Unsupported("ReloadSegmentDescriptors"),
        PackedIntegerUnary { .. }
        | PackedIntegerBinary { .. }
        | ReadScalarApplication { .. }
        | EstablishNativeCodeLayout { .. }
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
        | SelectImplementation { .. }
        | SelectMachine { .. }
        | CallMachine { .. }
        | CallDynamic { .. }
        | Call { .. }
        | CallUnit { .. }
        | CallStructuralScalar { .. }
        | CallStructural { .. }
        | CallStructuralWithScalarArguments { .. }
        | IntegerConstant { .. }
        | BooleanConstant { .. }
        | IeeeFloatConstant { .. }
        | IeeeFloatCompare { .. }
        | ScalarRepresentationView { .. }
        | NearestIeeeFloatFusedMultiplyAdd { .. }
        | BooleanStructuralField { .. }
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
        | SaturatingIntegerMultiply { .. } => Observation::Internal,
    }
}
