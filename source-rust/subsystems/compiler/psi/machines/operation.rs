// Support module defining `Operation`, `OperationKind`, and storage-location queries.

pub use super::operands::{
    ByteSequenceOperand, ElementViewRegion, ReferenceStorageView, StructuralStoreDisposition,
};
pub use super::operation_result::{
    OperationResult, StructuralOperationResult, StructuralResultClaimBinding,
};
use crate::{
    ClaimTransfer, CompletionReceipt, CrashRouteBucket, OutcomeSpecificCallEvidence,
    StructuralArgument, StructuralPathSegment,
};
use semantic_vocabulary::{
    BoundaryMachineId, CanonicalStructuralPathSegment, ClaimId, IeeeFloatValue, IntegerValue,
    MachineId, ObligationId, OperationId, PlaceId, ProofTerm, ScalarTerm, ServiceId,
    StructuralCaseId, StructuralDomainId, StructuralFieldId, StructuralTypeId,
    SuspensionCrossingId, ValueId,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Operation {
    pub static_reach_binding: Option<u32>, // Caller callback binder ordinal when this operation dispatches through a static binder.
    /// Keep the public entry contract beside this exact operation. The
    /// implementation remains the kind's physical target; no other call
    /// of that implementation acquires this route.
    pub required_contract: Option<semantic_vocabulary::ContractId>,
    pub suspension_crossing: Option<SuspensionCrossingId>, // Present only when this operation can actually suspend execution.
    pub id: OperationId, // Monotonically increasing across blocks in checked machines.
    pub result: OperationResult,
    pub kind: OperationKind,
}

impl Operation {
    pub const fn unsuspended(
        id: OperationId,
        result: OperationResult,
        kind: OperationKind,
    ) -> Self {
        Self {
            static_reach_binding: None,
            required_contract: None,
            suspension_crossing: None,
            id,
            result,
            kind,
        }
    }

    pub fn module_invocation(&self) -> Option<super::ModuleInvocationInputs<'_>> {
        let mut invocation = self.kind.module_invocation()?;
        invocation.required_contract = self.required_contract;
        Some(invocation)
    }

    pub fn declared_invocation(
        &self,
    ) -> Option<super::ModuleInvocationInputs<'_, super::TargetMachineCallable>> {
        let mut invocation = self.kind.declared_invocation()?;
        invocation.required_contract = self.required_contract;
        Some(invocation)
    }
}

/// Two observations of the same captured storage path. Only address
/// exposure yields an address that can participate in identity comparisons.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StorageLocationQuery {
    Address,
    Alignment,
}

impl StorageLocationQuery {
    pub fn admits_result(self, value_type: semantic_vocabulary::ScalarType) -> bool {
        use semantic_vocabulary::{IntegerSign, ScalarType};
        let ScalarType::Integer(integer) = value_type else {
            return false;
        };
        match self {
            Self::Address => integer.is_address(),
            Self::Alignment => {
                !integer.is_address()
                    && integer.bits() == Some(64)
                    && integer.sign() == IntegerSign::Unsigned
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OperationKind {
    /// Observe a runtime CPU feature in the selected target environment.
    CpuSupports {
        feature: language_core::cpu_features::CpuFeature,
    },
    ActivateTaskRegister {
        service: ServiceId,
        entries: u16,
        gdt: StructuralArgument,
        task_state: StructuralArgument,
        selector: ValueId,
        scratch: StructuralArgument,
    },
    PackedIntegerUnary {
        operation: semantic_vocabulary::PackedIntegerUnaryOperation,
        source: StructuralArgument,
    },
    PackedIntegerBinary {
        operation: semantic_vocabulary::PackedIntegerBinaryOperation,
        left: StructuralArgument,
        right: StructuralArgument,
    },
    PackedIntegerTernary {
        operation: semantic_vocabulary::PackedIntegerTernaryOperation,
        a: StructuralArgument,
        b: StructuralArgument,
        c: StructuralArgument,
    },
    PackedFloatUnary {
        operation: semantic_vocabulary::PackedFloatUnaryOperation,
        source: StructuralArgument,
    },
    PackedFloatBinary {
        operation: semantic_vocabulary::PackedFloatBinaryOperation,
        left: StructuralArgument,
        right: StructuralArgument,
    },
    PackedFloatTernary {
        operation: semantic_vocabulary::PackedFloatTernaryOperation,
        a: StructuralArgument,
        b: StructuralArgument,
        c: StructuralArgument,
    },
    ReadTaskRegister {
        service: ServiceId,
    },
    ReloadSegmentDescriptors {
        service: ServiceId,
        entries: u16,
        kind: language_core::descriptor_tables::SegmentReload,
        gdt: StructuralArgument,
        selector: ValueId,
        scratch: StructuralArgument,
    },
    ReadSegmentSelector {
        service: ServiceId,
        register: language_core::descriptor_tables::SegmentRegister,
    },
    ReadScalarApplication {
        application: semantic_vocabulary::ScalarApplicationId,
    },
    EstablishNativeCodeLayout {
        machine: MachineId,
    },
    /// Expose the runtime entry address of one exact selected executable machine.
    MachineAddress {
        machine: MachineId,
    },
    /// Establish a typed native reference from an address. The structural
    /// result determines the referent and shared or mutable access.
    BorrowAt {
        address: ValueId,
        element_count: Option<ValueId>,
    },
    /// Reborrow the selected shared reference or typed view with exclusive access while
    /// preserving its referent, bounds and remaining lifetime.
    UpgradeMutability {
        source: StructuralArgument,
    },
    StorageAddress {
        source: StructuralArgument,
    },
    /// Observe the alignment of this live projected location without lending
    /// the storage or loading the value at that location.
    StorageAlignment {
        source: StructuralArgument,
    },
    /// Read the declared element count of the selected live array. Runtime
    /// selectors in its path retain their ordinary bounds obligations.
    FixedArrayLength {
        source: StructuralArgument,
    },
    GlobalDescriptorTable {
        service: ServiceId,
        operation: language_core::inline_assembly::AsmGlobalDescriptorTableOperation,
        source: StructuralArgument,
    },
    /// Unprivileged x86-64 512-byte 16-byte-aligned FPU/SSE/MXCSR state save or restore
    /// (`fxsave64` / `fxrstor64`). Adds no hardware service reach.
    FxState {
        operation: language_core::inline_assembly::AsmFxStateOperation,
        source: StructuralArgument,
    },
    EstablishAccessReference {
        source: StructuralArgument,
        resident: Option<crate::ResidentReferenceSource>,
    },
    EstablishReference {
        source: StructuralArgument,
        storage: Option<ReferenceStorageView>,
    },
    ReleaseReference {
        source: PlaceId,
        path: Vec<StructuralPathSegment>,
    },
    EstablishScalarArray {
        elements: Vec<ValueId>,
    },
    EstablishActivationClaim {
        bound: u64,
        committed: ValueId,
        backing_type: StructuralTypeId,
        established_case: StructuralCaseId,
        rejected_case: StructuralCaseId,
    },
    ReleaseActivationClaim {
        source: StructuralArgument,
        claim: ClaimId,
    },
    SplitActivationClaim {
        source: StructuralArgument,
        claim: ClaimId,
        bound_at: u64,
        committed_at: ValueId,
        covered_case: StructuralCaseId,
        rejected_case: StructuralCaseId,
    },
    MergeActivationClaim {
        lower: StructuralArgument,
        upper: StructuralArgument,
        lower_claim: ClaimId,
        upper_claim: ClaimId,
        covered_case: StructuralCaseId,
        rejected_case: StructuralCaseId,
    },
    EstablishStructuralArray {
        elements: Vec<StructuralArgument>,
    },
    EstablishZeroedStructural {},
    EstablishStructuralLocal {},
    EstablishPrimitiveLocal {
        value: ValueId,
        range_obligation: Option<ObligationId>,
    },
    PrimitiveScalarRead {
        source: PlaceId,
        path: Vec<StructuralPathSegment>,
    },
    StructuralByteSequenceFieldLength {
        source: PlaceId,
        path: Vec<StructuralPathSegment>,
        field: StructuralFieldId,
    },
    StructuralByteSequenceFieldByteStore {
        destination: PlaceId,
        path: Vec<StructuralPathSegment>,
        field: StructuralFieldId,
        index: ValueId,
        value: ValueId,
        length: ValueId,
        obligation: ObligationId,
    },
    WriteOnlyPrimitiveStore {
        destination: PlaceId,
        path: Vec<StructuralPathSegment>,
        value: ValueId,
        range_obligation: Option<ObligationId>,
    },
    ByteSequenceStore {
        destination: PlaceId,
        source: PlaceId,
        length: ValueId,
        obligation: ObligationId,
    },
    StructuralByteSequenceFieldStore {
        destination: PlaceId,
        path: Vec<StructuralPathSegment>,
        field: StructuralFieldId,
        source: PlaceId,
        length: ValueId,
        obligation: ObligationId,
    },
    StructuralByteViewFieldStore {
        destination: PlaceId,
        path: Vec<StructuralPathSegment>,
        field: Option<StructuralFieldId>,
        source: PlaceId,
        predicate_obligation: Option<ObligationId>,
    },
    StructuralByteSequenceFieldRead {
        source: PlaceId,
        path: Vec<StructuralPathSegment>,
        field: StructuralFieldId,
        index: ValueId,
        length: ValueId,
        obligation: ObligationId,
    },
    StructuralScalarFieldStore {
        destination: PlaceId,
        path: Vec<StructuralPathSegment>,
        field: StructuralFieldId,
        value: ValueId,
        range_obligation: Option<ObligationId>,
    },
    MoveStructuralField {
        source: PlaceId,
        path: Vec<StructuralPathSegment>,
        field: Option<StructuralFieldId>,
    },
    StoreStructuralField {
        streaming: bool,
        disposition: StructuralStoreDisposition,
        destination: PlaceId,
        path: Vec<StructuralPathSegment>,
        field: Option<StructuralFieldId>,
        value: StructuralArgument,
    },
    EstablishScalarCase {
        result_case: StructuralCaseId,
        fields: Vec<crate::ScalarCaseField>,
    },
    EstablishStructuralCase {
        result_case: StructuralCaseId,
        fields: Vec<crate::RecordFieldInitializer>,
    },
    StructuralCaseMembership {
        source: PlaceId,
        path: Vec<StructuralPathSegment>,
        case: StructuralCaseId,
    },
    MoveStructuralValue {
        source: StructuralArgument,
    },
    /// Partition a complete owned record at its existing storage home.
    /// End its intrinsic wrapper claim or authorized selected cleanup;
    /// retain every component's independent claims and cleanup obligations.
    DecomposeStructuralValue {
        subject: StructuralArgument,
    },
    TransformContent {
        source: StructuralArgument,
        parents: Vec<StructuralArgument>,
        derivations: Vec<crate::ContentTransformationDerivation>,
    },
    StructuralLeafCopy {
        source: PlaceId,
        path: Vec<StructuralPathSegment>,
    },
    StructuralCaseLeafCopy {
        source: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
    },
    EstablishByteSequenceConcatenation {
        left: ByteSequenceOperand,
        right: ByteSequenceOperand,
        capacity_obligation: ObligationId,
    },
    EstablishByteSequenceLiteral {
        destination: PlaceId,
        bytes: Vec<u8>,
        qualifications: Vec<StructuralDomainId>,
    },
    ByteSequenceLength {
        source: StructuralArgument,
    },
    ByteSequenceRead {
        source: StructuralArgument,
        index: ValueId,
        length: ValueId,
        obligation: ObligationId,
    },
    ByteSequenceWrite {
        destination: StructuralArgument,
        index: ValueId,
        value: ValueId,
        length: ValueId,
        obligation: ObligationId,
    },
    ByteSequenceSubslice {
        source: StructuralArgument,
        start: ValueId,
        end: ValueId,
        length: ValueId,
        obligation: ObligationId,
    },
    ByteSequencePredicate {
        operand: ByteSequenceOperand,
        predicate: crate::ByteSequencePredicate,
    },
    ByteSequenceEqual {
        left: ByteSequenceOperand,
        right: ByteSequenceOperand,
    },
    EstablishElementView {
        destination: PlaceId,
        source: StructuralArgument,
        element: StructuralTypeId,
        region: ElementViewRegion,
    },
    EstablishMutableElementView {
        destination: PlaceId,
        source: StructuralArgument,
        element: StructuralTypeId,
        region: ElementViewRegion,
    },
    ElementViewLength {
        source: StructuralArgument,
    },
    ElementViewRead {
        source: StructuralArgument,
        index: ValueId,
        length: ValueId,
        obligation: ObligationId,
        path: Vec<StructuralPathSegment>,
    },
    ElementViewSubslice {
        source: StructuralArgument,
        start: ValueId,
        end: ValueId,
        length: ValueId,
        obligation: ObligationId,
    },
    /// A reference to the elements of a view as one fixed array. `extent` is
    /// the result type's array extent, and `obligation` proves the view's
    /// whole `length` equal to it. The reference borrows the view's backing with the view's
    /// access; nothing is copied.
    ElementViewFixedArray {
        source: StructuralArgument,
        length: ValueId,
        extent: u64,
        obligation: ObligationId,
    },
    ElementViewWrite {
        destination: StructuralArgument,
        path: Vec<StructuralPathSegment>,
        index: ValueId,
        value: ValueId,
        length: ValueId,
        obligation: ObligationId,
    },
    EstablishTrivialAffineLocal {
        destination: PlaceId,
    },
    EstablishRecord {
        fields: Vec<crate::RecordFieldInitializer>,
    },
    SelectMachine {
        descriptor: semantic_vocabulary::MachineDescriptorId,
    },
    /// Calls the evaluated machine value under its retained callable contract.
    /// The descriptor supplies code; it never supplies an implicit argument.
    CallMachine {
        callee: ValueId,
        contract: semantic_vocabulary::CallableContractId,
        arguments: crate::ThinList<ValueId>,
        erased_arguments: crate::ThinList<ScalarTerm>,
        erased_proof_arguments: crate::ThinList<ProofTerm>,
        structural_arguments: crate::ThinList<StructuralArgument>,
        claim_transfers: crate::ThinList<ClaimTransfer>,
        requirement_obligations: crate::ThinList<ObligationId>,
        crash_continuations: crate::ThinList<CrashRouteBucket>,
    },
    Call {
        callee: MachineId,
        arguments: crate::ThinList<ValueId>,
        erased_arguments: crate::ThinList<ScalarTerm>,
        erased_proof_arguments: crate::ThinList<ProofTerm>,
        requirement_obligations: crate::ThinList<ObligationId>,
        crash_continuations: crate::ThinList<CrashRouteBucket>,
    },
    CallUnit {
        callee: MachineId,
        arguments: crate::ThinList<ValueId>,
        erased_arguments: crate::ThinList<ScalarTerm>,
        erased_proof_arguments: crate::ThinList<ProofTerm>,
        structural_arguments: crate::ThinList<StructuralArgument>,
        claim_transfers: crate::ThinList<ClaimTransfer>,
        requirement_obligations: crate::ThinList<ObligationId>,
        crash_continuations: crate::ThinList<CrashRouteBucket>,
    },
    CallStructuralScalar {
        callee: MachineId,
        arguments: crate::ThinList<ValueId>,
        erased_arguments: crate::ThinList<ScalarTerm>,
        erased_proof_arguments: crate::ThinList<ProofTerm>,
        structural_arguments: crate::ThinList<StructuralArgument>,
        claim_transfers: crate::ThinList<ClaimTransfer>,
        requirement_obligations: crate::ThinList<ObligationId>,
        crash_continuations: crate::ThinList<CrashRouteBucket>,
    },
    CallStructural {
        callee: MachineId,
        structural_arguments: crate::ThinList<StructuralArgument>,
        claim_transfers: crate::ThinList<ClaimTransfer>,
        requirement_obligations: crate::ThinList<ObligationId>,
        crash_continuations: crate::ThinList<CrashRouteBucket>,
        selected_evidence: crate::ThinList<OutcomeSpecificCallEvidence>,
    },
    CallStructuralWithScalarArguments {
        callee: MachineId,
        arguments: crate::ThinList<ValueId>,
        erased_arguments: crate::ThinList<ScalarTerm>,
        erased_proof_arguments: crate::ThinList<ProofTerm>,
        structural_arguments: crate::ThinList<StructuralArgument>,
        claim_transfers: crate::ThinList<ClaimTransfer>,
        requirement_obligations: crate::ThinList<ObligationId>,
        crash_continuations: crate::ThinList<CrashRouteBucket>,
        selected_evidence: crate::ThinList<OutcomeSpecificCallEvidence>,
    },
    BoundaryCall {
        boundary: BoundaryMachineId,
        arguments: crate::ThinList<ValueId>,
        structural_arguments: crate::ThinList<StructuralArgument>,
        completion_receipts: crate::ThinList<CompletionReceipt>,
        requirement_obligations: crate::ThinList<ObligationId>,
    },
    PortWrite {
        service: ServiceId,
        port: u16,
        value: u8,
    },
    RegisterAccess {
        service: Option<ServiceId>,
        event: super::RegisterAccessEvent,
    },
    IntegerConstant {
        value: IntegerValue,
    },
    BooleanConstant {
        value: bool,
    },
    IeeeFloatConstant {
        value: IeeeFloatValue,
    },
    FloatResultPolicy {
        policy: crate::FloatResultPolicy,
    },
    IeeeFloatCompare {
        comparison: semantic_vocabulary::IeeeFloatComparisonOperation,
        left: ValueId,
        right: ValueId,
    },
    ScalarRepresentationView {
        operand: ValueId,
        landing_obligation: Option<ObligationId>,
    },
    NearestIeeeFloatFusedMultiplyAdd {
        left: ValueId,
        right: ValueId,
        addend: ValueId,
    },
    ScalarStructuralField {
        source: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        field: StructuralFieldId,
    },
    BooleanNot {
        operand: ValueId,
    },
    BooleanEqual {
        left: ValueId,
        right: ValueId,
    },
    IntegerEqual {
        left: ValueId,
        right: ValueId,
    },
    IntegerLessThan {
        left: ValueId,
        right: ValueId,
    },
    IntegerLessOrEqual {
        left: ValueId,
        right: ValueId,
    },
    IntegerBitwiseNot {
        operand: ValueId,
    },
    IntegerBitOp {
        operation: semantic_vocabulary::ScalarBitOperation,
        operand: ValueId,
    },
    IntegerWiden {
        operand: ValueId,
    },
    IntegerExactCast {
        operand: ValueId,
        obligation: ObligationId,
    },
    IntegerBitwiseAnd {
        left: ValueId,
        right: ValueId,
    },
    IntegerBitwiseOr {
        left: ValueId,
        right: ValueId,
    },
    IntegerBitwiseXor {
        left: ValueId,
        right: ValueId,
    },
    WrappingIntegerShiftLeft {
        value: ValueId,
        count: ValueId,
    },
    WrappingIntegerShiftRight {
        value: ValueId,
        count: ValueId,
    },
    ExactIntegerShiftLeft {
        value: ValueId,
        count: ValueId,
        obligation: ObligationId,
    },
    ExactIntegerShiftRight {
        value: ValueId,
        count: ValueId,
        obligation: ObligationId,
    },
    ExactIntegerAdd {
        left: ValueId,
        right: ValueId,
        obligation: ObligationId,
    },
    ExactIntegerSubtract {
        left: ValueId,
        right: ValueId,
        obligation: ObligationId,
    },
    ExactIntegerMultiply {
        left: ValueId,
        right: ValueId,
        obligation: ObligationId,
    },
    ExactIntegerDivide {
        left: ValueId,
        right: ValueId,
        obligation: ObligationId,
    },
    ExactIntegerRemainder {
        left: ValueId,
        right: ValueId,
        obligation: ObligationId,
    },
    WrappingIntegerDivide {
        left: ValueId,
        right: ValueId,
        obligation: ObligationId,
    },
    WrappingIntegerRemainder {
        left: ValueId,
        right: ValueId,
        obligation: ObligationId,
    },
    SaturatingIntegerDivide {
        left: ValueId,
        right: ValueId,
        obligation: ObligationId,
    },
    SaturatingIntegerRemainder {
        left: ValueId,
        right: ValueId,
        obligation: ObligationId,
    },
    WrappingIntegerAdd {
        left: ValueId,
        right: ValueId,
    },
    SaturatingIntegerAdd {
        left: ValueId,
        right: ValueId,
    },
    WrappingIntegerSubtract {
        left: ValueId,
        right: ValueId,
    },
    SaturatingIntegerSubtract {
        left: ValueId,
        right: ValueId,
    },
    WrappingIntegerMultiply {
        left: ValueId,
        right: ValueId,
    },
    SaturatingIntegerMultiply {
        left: ValueId,
        right: ValueId,
    },
    TrappingInteger {
        operation: crate::TrappingIntegerOperation,
    },
    AtomicAccess {
        place: PlaceId,
        path: Vec<StructuralPathSegment>,
        event: crate::AtomicAccessEvent,
        resident_obligation: Option<semantic_vocabulary::ObligationId>,
    },
    AtomicFence {
        ordering: language_core::atomic::FenceOrdering,
    },
    /// Eager branchless scalar selection (`|secret|::select`).
    ScalarSelect {
        condition: ValueId,
        when_true: ValueId,
        when_false: ValueId,
    },
    /// Explicit scalar classification (`public as Secret<T>`).
    ScalarClassify {
        value: ValueId,
    },
    /// Explicit scalar release (`|secret|::declassify`), releasing only its result.
    ScalarDeclassify {
        value: ValueId,
        service: Option<ServiceId>,
    },
    /// Zero-copy public-to-secret reclassification of a shared element view or consumed owned fixed array.
    ReclassifyStorage {
        source: StructuralArgument,
    },
}
