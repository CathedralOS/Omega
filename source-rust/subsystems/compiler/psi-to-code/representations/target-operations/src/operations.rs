// Ordered nonterminal target instructions (`TargetInstruction`, `TargetUnitOperation`) and
// producer/result-home queries used by legalization and home assignment.

use crate::{
    BoundaryByteSequenceArgument, BoundaryExecutionBinding, BoundaryRealization,
    BoundaryScalarArgument, ExternalExecutionBinding, NormalizedForeignCallBinding,
    TargetBoundaryResult, TargetStructuralArgument, TargetStructuralHomeRequirement,
    TargetUnitScalarArgumentSource, TargetUnitScalarCallArgument, TargetUnitScalarHomeRequirement,
};
use crate::{
    NativeCallOrigin, TargetFloatResultPolicy, TargetInstallationCall, TargetStructuralRuntimeIndex,
};
use calling_conventions::{CallPlan, ValueShape};
use operation_evidence::completion_claims::CompletionClaimSource;
use operation_operands::values::AbstractResult;
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, ClosedIntegerType, EdgeId, IeeeFloatFormat, IeeeFloatValue,
    IntegerType, IntegerValue, MachineId, OperationId, PlaceId, ServiceId, StructuralFieldId,
    ValueId,
};
use terminal_psi::{
    ClaimTransfer, CompletionReceipt, CrashRouteBucket, StructuralArgument,
    StructuralOperationResult, StructuralPathSegment, StructuralPlaceDeclaration,
    StructuralTypeDeclaration, TerminalAffineCleanupAction,
};

/// One input operation's identity and execution obligations, without its old body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetInstructionSource {
    pub operation: OperationId,
    pub result: Option<operation_evidence::provenance::ValueDefinition>,
    pub metadata: crate::TargetOperationMetadata,
}

/// A target instruction owns both its operation and the obligations it carries.
/// Only compiler-introduced cleanup calls have no authored instruction source;
/// their exact cleanup owner remains in the call itself.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetInstruction {
    pub source: Option<TargetInstructionSource>,
    pub kind: TargetUnitOperation,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetUnitOperation {
    InstallStaticInterrupt {
        psi_operation: OperationId,
        boundary: BoundaryMachineId,
        arguments: std::sync::Arc<[StructuralArgument]>,
        indices: std::sync::Arc<[std::sync::Arc<[TargetStructuralRuntimeIndex]>]>,
        calls: [TargetInstallationCall; 2],
        result_home: TargetUnitScalarHomeRequirement,
    },
    StaticInterrupt {
        psi_operation: OperationId,
        boundary: BoundaryMachineId,
        operation: language_core::static_interrupts::StaticInterruptOperation,
        token: StructuralArgument,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
        result_home: Option<TargetStructuralHomeRequirement>,
    },
    AccessLifecycle {
        psi_operation: OperationId,
        boundary: BoundaryMachineId,
        operands: operation_operands::access_lifecycles::AccessLifecycleOperands,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
        result_home: TargetStructuralHomeRequirement,
    },
    EstablishActivationClaim {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        bound: u64,
        committed: TargetUnitScalarArgumentSource,
        backing_type: semantic_vocabulary::StructuralTypeId,
        established_case: semantic_vocabulary::StructuralCaseId,
        rejected_case: semantic_vocabulary::StructuralCaseId,
    },
    ReleaseActivationClaim {
        psi_operation: OperationId,
        source: StructuralArgument,
        claim: semantic_vocabulary::ClaimId,
    },
    SplitActivationClaim {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        source: StructuralArgument,
        claim: semantic_vocabulary::ClaimId,
        bound_at: u64,
        committed: TargetUnitScalarArgumentSource,
        covered_case: semantic_vocabulary::StructuralCaseId,
        rejected_case: semantic_vocabulary::StructuralCaseId,
    },
    MergeActivationClaim {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        lower: StructuralArgument,
        upper: StructuralArgument,
        lower_claim: semantic_vocabulary::ClaimId,
        upper_claim: semantic_vocabulary::ClaimId,
        covered_case: semantic_vocabulary::StructuralCaseId,
        rejected_case: semantic_vocabulary::StructuralCaseId,
    },
    CoreResidentStore {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        address: ValueId,
        value: crate::CoreResidentValueSource,
        result_byte_size: u32,
        result_alignment: u32,
    },
    CoreResidentLoad {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        address: ValueId,
        value_offset: u32,
        value_byte_size: u32,
        result_byte_size: u32,
        result_alignment: u32,
    },
    CoreResidentProject {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        address_source: crate::CoreResidentAddressSource,
        scalar_codec: Option<u64>,
    },
    EstablishNativeCodeLayout {
        psi_operation: OperationId,
        result_home: crate::TargetStructuralHomeRequirement,
        machine: semantic_vocabulary::MachineId,
    },
    AccessorScalarAccess {
        psi_operation: OperationId,
        boundary: BoundaryMachineId,
        realization: std::sync::Arc<crate::AccessorScalarAccessRealization>,
        location: StructuralArgument,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
        transfer: crate::storage::AccessorTransfer<
            TargetUnitScalarArgumentSource,
            TargetStructuralRuntimeIndex,
            TargetStructuralHomeRequirement,
        >,
        result_home: Option<TargetUnitScalarHomeRequirement>,
    },
    AtomicFence {
        psi_operation: OperationId,
        ordering: terminal_psi::FenceOrdering,
    },
    SelectMachine {
        result_home: TargetUnitScalarHomeRequirement,
        descriptor: semantic_vocabulary::MachineDescriptorId,
    },
    FloatResultPolicy {
        psi_operation: OperationId,
        result_home: TargetUnitScalarHomeRequirement,
        format: IeeeFloatFormat,
        policy: TargetFloatResultPolicy,
    },
    AtomicAccess {
        psi_operation: OperationId,
        location: StructuralArgument,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
        // Storage width already established from the closed logical cell.
        // AtomicBool's byte carrier need not occur as a source integer type.
        scalar_type: ClosedIntegerType,
        field_byte_offset: u32,
        event: terminal_psi::AtomicAccessEvent,
        operands: std::sync::Arc<[TargetUnitScalarArgumentSource]>,
        result_home: Option<TargetUnitScalarHomeRequirement>,
        outcome_home: Option<TargetStructuralHomeRequirement>,
    },
    IeeeFloatCompare {
        result_home: TargetUnitScalarHomeRequirement,
        comparison: semantic_vocabulary::IeeeFloatComparisonOperation,
        format: IeeeFloatFormat,
        left: TargetUnitScalarArgumentSource,
        right: TargetUnitScalarArgumentSource,
    },
    ScalarRepresentationView {
        result_home: TargetUnitScalarHomeRequirement,
        operand: TargetUnitScalarArgumentSource,
    },
    ScalarSelect {
        result_home: TargetUnitScalarHomeRequirement,
        condition: TargetUnitScalarArgumentSource,
        when_true: TargetUnitScalarArgumentSource,
        when_false: TargetUnitScalarArgumentSource,
    },
    ScalarClassify {
        result_home: TargetUnitScalarHomeRequirement,
        value: TargetUnitScalarArgumentSource,
    },
    ScalarDeclassify {
        result_home: TargetUnitScalarHomeRequirement,
        value: TargetUnitScalarArgumentSource,
    },
    IeeeFloatClassify {
        psi_operation: OperationId,
        boundary: BoundaryMachineId,
        execution: BoundaryExecutionBinding,
        realization: crate::NearestIeeeFloatArithmeticRealization,
        result_home: TargetStructuralHomeRequirement,
        argument: TargetUnitScalarArgumentSource,
    },
    ProgramImageAddress {
        psi_operation: OperationId,
        boundary: BoundaryMachineId,
        execution: BoundaryExecutionBinding,
        result_home: TargetUnitScalarHomeRequirement,
    },
    MachineAddress {
        psi_operation: OperationId,
        machine: semantic_vocabulary::MachineId,
        result_home: TargetUnitScalarHomeRequirement,
    },
    NearestIeeeFloatArithmetic {
        psi_operation: OperationId,
        boundary: BoundaryMachineId,
        execution: BoundaryExecutionBinding,
        realization: crate::NearestIeeeFloatArithmeticRealization,
        result_home: TargetUnitScalarHomeRequirement,
        arguments: std::sync::Arc<[TargetUnitScalarArgumentSource]>,
    },
    EstablishPrimitiveLocal {
        psi_operation: OperationId,
        result: StructuralOperationResult,
        value: AbstractResult,
        shape: ValueShape,
    },
    PrimitiveLocalStore {
        psi_operation: OperationId,
        destination: PlaceId,
        value: AbstractResult,
    },
    ObserveStorageLocation {
        query: terminal_psi::StorageLocationQuery,
        psi_operation: OperationId,
        result: AbstractResult,
        source: PlaceId,
        path: std::sync::Arc<[StructuralPathSegment]>,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
    },
    PrimitiveScalarRead {
        /// Type of the stored scalar before a dependent callable field is opened.
        storage_scalar: semantic_vocabulary::ScalarType,
        psi_operation: OperationId,
        result: AbstractResult,
        source: PlaceId,
        path: std::sync::Arc<[StructuralPathSegment]>,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
    },
    StructuralCaseMembership {
        psi_operation: OperationId,
        result: AbstractResult,
        source: PlaceId,
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
        tag_byte_offset: u32,
        tag_byte_size: u8,
        discriminant: calling_conventions::SumDiscriminantEncoding,
        case: semantic_vocabulary::StructuralCaseId,
        case_tag: u64,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
        /// Pointer words crossed before the tag load, in chase order.
        pointer_slots: std::sync::Arc<[crate::TargetCasePointerSlot]>,
    },
    StructuralScalarFieldRead {
        psi_operation: OperationId,
        result: AbstractResult,
        source: StructuralArgument,
        case: Option<semantic_vocabulary::StructuralCaseId>,
        field: StructuralFieldId,
    },
    StructuralLeafCopy {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        source: PlaceId,
        path: operation_operands::structural_stores::StructuralCopyPath,
        byte_offset: u32,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
    },
    StoreStructuralField {
        streaming: bool,
        psi_operation: OperationId,
        destination: operation_operands::structural_stores::StructuralScalarStoreDestination,
        path: std::sync::Arc<[StructuralPathSegment]>,
        field: Option<StructuralFieldId>,
        value: PlaceId,
        /// Declared type of the owned value written into the field. Selection
        /// derives the store's shape from it through the shared type catalog.
        value_type: semantic_vocabulary::StructuralTypeId,
        byte_offset: u32,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
    },
    StructuralByteSequenceFieldRead {
        psi_operation: OperationId,
        result: AbstractResult,
        source: StructuralArgument,
        field: StructuralFieldId,
        index: TargetUnitScalarArgumentSource,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
    },
    StructuralByteSequenceFieldLength {
        psi_operation: OperationId,
        result: AbstractResult,
        source: StructuralArgument,
        field: StructuralFieldId,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
    },
    ScalarDefinition {
        result_home: TargetUnitScalarHomeRequirement,
        expression: crate::TargetScalarExpression,
    },
    ByteSequenceStore {
        psi_operation: OperationId,
        destination: PlaceId,
        source: PlaceId,
        length: TargetUnitScalarArgumentSource,
        obligation: semantic_vocabulary::ObligationId,
    },
    StructuralByteSequenceFieldStore {
        psi_operation: OperationId,
        destination: StructuralArgument,
        field: StructuralFieldId,
        source: PlaceId,
        length: TargetUnitScalarArgumentSource,
        obligation: semantic_vocabulary::ObligationId,
    },
    StructuralByteViewFieldStore {
        psi_operation: OperationId,
        destination: StructuralArgument,
        field: Option<StructuralFieldId>,
        source: PlaceId,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
    },
    StructuralByteSequenceFieldByteStore {
        psi_operation: OperationId,
        destination: StructuralArgument,
        field: StructuralFieldId,
        index: TargetUnitScalarArgumentSource,
        value: TargetUnitScalarArgumentSource,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
    },
    ByteSequenceSubslice {
        result: StructuralOperationResult,
        view: crate::TargetByteView,
    },
    EstablishElementView {
        result: StructuralOperationResult,
        view: crate::TargetElementView,
    },
    ElementViewSubslice {
        result: StructuralOperationResult,
        view: crate::TargetElementView,
    },
    ByteSequenceWrite {
        psi_operation: OperationId,
        destination: terminal_psi::StructuralArgument,
        indices: std::sync::Arc<[crate::TargetStructuralRuntimeIndex]>,
        index: TargetUnitScalarArgumentSource,
        value: TargetUnitScalarArgumentSource,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
    },
    ElementViewWrite {
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
        psi_operation: OperationId,
        destination: terminal_psi::StructuralArgument,
        indices: std::sync::Arc<[crate::TargetStructuralRuntimeIndex]>,
        index: TargetUnitScalarArgumentSource,
        value: TargetUnitScalarArgumentSource,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
    },
    EstablishByteSequenceConcatenation {
        psi_operation: OperationId,
        result: StructuralOperationResult,
        left: terminal_psi::control_flow::ByteSequenceOperand,
        right: terminal_psi::control_flow::ByteSequenceOperand,
        capacity_obligation: semantic_vocabulary::ObligationId,
    },
    EstablishByteSequenceLiteral {
        psi_operation: OperationId,
        place: StructuralPlaceDeclaration,
        structural_type: StructuralTypeDeclaration,
        bytes: std::sync::Arc<[u8]>,
        qualifications: std::sync::Arc<[semantic_vocabulary::StructuralDomainId]>,
    },
    IntegerConstant {
        psi_operation: OperationId,
        result: ValueId,
        scalar_type: IntegerType,
        value: IntegerValue,
    },
    WideIntegerConstant {
        psi_operation: OperationId,
        result: ValueId,
        scalar_type: IntegerType,
        limbs: std::sync::Arc<[u64]>,
    },
    BooleanConstant {
        result_type: semantic_vocabulary::ScalarType,
        psi_operation: OperationId,
        result: ValueId,
        value: bool,
    },
    WriteOnlyPrimitiveStore {
        psi_operation: OperationId,
        destination: operation_operands::structural_stores::StructuralScalarStoreDestination,
        path: std::sync::Arc<[StructuralPathSegment]>,
        destination_type: StructuralTypeDeclaration,
        destination_storage: crate::TargetStructuralArgumentSource,
        source: TargetUnitScalarArgumentSource,
        /// Offset of the leaf in the backing reached by the path.
        byte_offset: u32,
        byte_size: u32,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
    },
    StructuralScalarFieldStore {
        psi_operation: OperationId,
        destination: operation_operands::structural_stores::StructuralScalarStoreDestination,
        path: std::sync::Arc<[StructuralPathSegment]>,
        field: StructuralFieldId,
        storage_scalar: semantic_vocabulary::ScalarType,
        destination_storage: crate::TargetStructuralArgumentSource,
        field_byte_offset: u32,
        /// Exact physical write envelope, not the semantic register width.
        field_byte_size: u32,
        source: TargetUnitScalarArgumentSource,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
    },
    IeeeFloatConstant {
        psi_operation: OperationId,
        result: ValueId,
        value: IeeeFloatValue,
    },
    /// Retain the checked custody partition without moving bytes or defining a value.
    DecomposeStructuralValue {
        psi_operation: OperationId,
        subject: StructuralArgument,
    },
    EstablishTrivialAffineLocal {
        psi_operation: OperationId,
        place: StructuralPlaceDeclaration,
        structural_type: StructuralTypeDeclaration,
    },
    EstablishZeroedStructural {
        psi_operation: OperationId,
        result_home: crate::TargetStructuralHomeRequirement,
    },
    EstablishStructuralLocal {
        psi_operation: OperationId,
        result_home: crate::TargetStructuralHomeRequirement,
    },
    EstablishRecord {
        psi_operation: OperationId,
        result_home: crate::TargetStructuralHomeRequirement,
        instantiated: operation_operands::structural_stores::InstantiatedFieldTypes,
        fields: std::sync::Arc<[terminal_psi::RecordFieldInitializer]>,
    },
    EstablishAccessReference {
        psi_operation: OperationId,
        result_home: crate::TargetStructuralHomeRequirement,
        source: StructuralArgument,
        correspondence: operation_operands::access_references::AccessReferenceBacking,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
    },
    BorrowAt {
        psi_operation: OperationId,
        result_home: crate::TargetStructuralHomeRequirement,
        address: ValueId,
        element_count: Option<ValueId>,
    },
    UpgradeMutability {
        psi_operation: OperationId,
        result_home: crate::TargetStructuralHomeRequirement,
        source: StructuralArgument,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
    },
    EstablishReference {
        psi_operation: OperationId,
        result_home: crate::TargetStructuralHomeRequirement,
        source: StructuralArgument,
        storage: Option<terminal_psi::ReferenceStorageView>,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
    },
    /// A shared `[T; extent]` reference to the whole window of a measured
    /// element or byte view; its native value addresses the view's payload.
    ElementViewFixedArray {
        psi_operation: OperationId,
        result_home: crate::TargetStructuralHomeRequirement,
        source: StructuralArgument,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
        length: ValueId,
        extent: u64,
        obligation: semantic_vocabulary::ObligationId,
    },
    ReleaseReference {
        psi_operation: OperationId,
        source: PlaceId,
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
    },
    CleanupCall {
        owner: crate::CallSiteOwner,
        callee: MachineId,
        call_plan: CallPlan,
        arguments: std::sync::Arc<[TargetStructuralArgument]>,
        claim_transfers: std::sync::Arc<[ClaimTransfer]>,
        // Exact source-checked prerequisites authenticated at native receiving.
        requirement_obligations: std::sync::Arc<[semantic_vocabulary::ObligationId]>,
    },
    Call {
        origin: NativeCallOrigin,
        psi_operation: OperationId,
        suspension_crossing: Option<semantic_vocabulary::SuspensionCrossingId>,
        target: crate::AbstractCallTarget,
        call_plan: CallPlan,
        result: crate::TargetCallResult,
        scalar_arguments: std::sync::Arc<[TargetUnitScalarCallArgument]>,
        arguments: std::sync::Arc<[TargetStructuralArgument]>,
        access_bindings: std::sync::Arc<[crate::TargetAccessCallBinding]>,
        claim_transfers: std::sync::Arc<[ClaimTransfer]>,
        requirement_obligations: std::sync::Arc<[semantic_vocabulary::ObligationId]>,
        crash_continuations: std::sync::Arc<[CrashRouteBucket]>,
    },
    PackedIntegerUnary {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        operation: semantic_vocabulary::PackedIntegerUnaryOperation,
        source: terminal_psi::StructuralArgument,
    },
    PackedIntegerBinary {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        operation: semantic_vocabulary::PackedIntegerBinaryOperation,
        left: terminal_psi::StructuralArgument,
        right: terminal_psi::StructuralArgument,
    },
    PackedFloatUnary {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        operation: semantic_vocabulary::PackedFloatUnaryOperation,
        source: terminal_psi::StructuralArgument,
    },
    PackedFloatBinary {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        operation: semantic_vocabulary::PackedFloatBinaryOperation,
        left: terminal_psi::StructuralArgument,
        right: terminal_psi::StructuralArgument,
    },
    PackedIntegerTernary {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        operation: semantic_vocabulary::PackedIntegerTernaryOperation,
        a: terminal_psi::StructuralArgument,
        b: terminal_psi::StructuralArgument,
        c: terminal_psi::StructuralArgument,
    },
    PackedFloatTernary {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        operation: semantic_vocabulary::PackedFloatTernaryOperation,
        a: terminal_psi::StructuralArgument,
        b: terminal_psi::StructuralArgument,
        c: terminal_psi::StructuralArgument,
    },
    EstablishScalarArray {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        elements: std::sync::Arc<[ValueId]>,
        storage: calling_conventions::terminal_layout::ScalarArrayStorage,
    },
    EstablishStructuralArray {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        elements: std::sync::Arc<[terminal_psi::StructuralArgument]>,
    },
    EstablishCase {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        result_case: semantic_vocabulary::StructuralCaseId,
        fields: std::sync::Arc<[terminal_psi::RecordFieldInitializer]>,
    },
    NormalizedForeignCall {
        psi_operation: OperationId,
        suspension_crossing: Option<semantic_vocabulary::SuspensionCrossingId>,
        boundary: BoundaryMachineId,
        provider_execution: ExternalExecutionBinding,
        binding: std::sync::Arc<NormalizedForeignCallBinding>,
        scalar_arguments: std::sync::Arc<[TargetUnitScalarCallArgument]>,
        structural_arguments: std::sync::Arc<[TargetStructuralArgument]>,
        result: TargetBoundaryResult,
        descriptor_input: Option<crate::DescriptorInputGuard>,
    },
    PortWrite {
        psi_operation: OperationId,
        service: ServiceId,
        port: u16,
        value: u8,
    },
    ActivateTaskRegister {
        psi_operation: OperationId,
        service: ServiceId,
        entries: u16,
        gdt: StructuralArgument,
        task_state: StructuralArgument,
        selector: TargetUnitScalarArgumentSource,
        scratch: StructuralArgument,
        indices: [std::sync::Arc<[TargetStructuralRuntimeIndex]>; 3],
        result_home: TargetUnitScalarHomeRequirement,
    },
    ReloadSegmentDescriptors {
        psi_operation: OperationId,
        service: ServiceId,
        entries: u16,
        kind: terminal_psi::SegmentReload,
        gdt: StructuralArgument,
        selector: TargetUnitScalarArgumentSource,
        scratch: StructuralArgument,
        indices: [std::sync::Arc<[TargetStructuralRuntimeIndex]>; 2],
        result_home: TargetUnitScalarHomeRequirement,
    },
    ReadSegmentSelector {
        psi_operation: OperationId,
        service: ServiceId,
        register: terminal_psi::SegmentRegister,
        result_home: TargetUnitScalarHomeRequirement,
    },
    ReadTaskRegister {
        psi_operation: OperationId,
        service: ServiceId,
        result_home: TargetUnitScalarHomeRequirement,
    },
    GlobalDescriptorTable {
        psi_operation: OperationId,
        service: ServiceId,
        operation: terminal_psi::GlobalDescriptorTableOperation,
        source: terminal_psi::StructuralArgument,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
    },
    FxState {
        psi_operation: OperationId,
        operation: terminal_psi::FxStateOperation,
        source: terminal_psi::StructuralArgument,
        indices: std::sync::Arc<[TargetStructuralRuntimeIndex]>,
    },
    RegisterAccess {
        psi_operation: OperationId,
        service: Option<ServiceId>,
        event: terminal_psi::RegisterAccessEvent<TargetUnitScalarArgumentSource>,
        result_home: Option<TargetUnitScalarHomeRequirement>,
    },
    BoundarySettlement {
        psi_operation: OperationId,
        boundary: BoundaryMachineId,
        result: TargetBoundaryResult,
        execution: BoundaryExecutionBinding,
        realization: BoundaryRealization,
        scalar_arguments: std::sync::Arc<[BoundaryScalarArgument]>,
        runtime_scalar_arguments: std::sync::Arc<[TargetUnitScalarCallArgument]>,
        arguments: std::sync::Arc<[StructuralArgument]>,
        byte_sequence_arguments: std::sync::Arc<[BoundaryByteSequenceArgument]>,
        completion_claim_sources: std::sync::Arc<[CompletionClaimSource]>,
        completion_receipts: std::sync::Arc<[CompletionReceipt]>,
    },
    Continue {
        psi_edge: EdgeId,
        source_block: BlockId,
        target_block: BlockId,
        bindings: std::sync::Arc<[operation_operands::values::ValueBinding]>,
        cleanup_actions: std::sync::Arc<[TerminalAffineCleanupAction]>,
    },
    Return {
        psi_edge: EdgeId,
        cleanup_actions: std::sync::Arc<[TerminalAffineCleanupAction]>,
    },
}

#[cfg(all(test, target_pointer_width = "64"))]
#[test]
fn target_instructions_keep_structural_calls_and_foreign_bindings_out_of_line() {
    // A target instruction should fit in less than a KiB even with its
    // evidence. A scalar call result never reserves a structural contract.
    assert!(size_of::<TargetInstruction>() < 1024);
    assert!(size_of::<crate::TargetCallResult>() < size_of::<crate::TargetStructuralCallResult>());
}

impl TargetUnitOperation {
    pub const fn installation_operation(&self) -> Option<OperationId> {
        if let Self::InstallStaticInterrupt { psi_operation, .. } = self {
            Some(*psi_operation)
        } else {
            None
        }
    }

    pub fn structural_result(&self) -> Option<(OperationId, &StructuralOperationResult)> {
        match self {
            Self::ByteSequenceSubslice {
                result,
                view:
                    crate::TargetByteView::Subslice {
                        psi_operation,
                        place,
                        ..
                    },
            }
            | Self::ElementViewSubslice {
                result,
                view:
                    crate::TargetElementView::Subslice {
                        psi_operation,
                        place,
                        ..
                    },
            }
            | Self::EstablishElementView {
                result,
                view:
                    crate::TargetElementView::Established {
                        psi_operation,
                        place,
                        ..
                    },
            } if *place == result.place => Some((*psi_operation, result)),
            Self::EstablishPrimitiveLocal {
                psi_operation,
                result,
                ..
            }
            | Self::EstablishByteSequenceConcatenation {
                psi_operation,
                result,
                ..
            } => Some((*psi_operation, result)),
            Self::Call {
                psi_operation,
                result: crate::TargetCallResult::Structural(contract),
                ..
            } => Some((*psi_operation, &contract.result)),
            Self::InstallStaticInterrupt { .. }
            | Self::StaticInterrupt { .. }
            | Self::AccessLifecycle { .. }
            | Self::EstablishActivationClaim { .. }
            | Self::ReleaseActivationClaim { .. }
            | Self::SplitActivationClaim { .. }
            | Self::MergeActivationClaim { .. }
            | Self::CoreResidentStore { .. }
            | Self::CoreResidentLoad { .. }
            | Self::CoreResidentProject { .. }
            | Self::EstablishNativeCodeLayout { .. }
            | Self::AccessorScalarAccess { .. }
            | Self::AtomicFence { .. }
            | Self::SelectMachine { .. }
            | Self::FloatResultPolicy { .. }
            | Self::AtomicAccess { .. }
            | Self::IeeeFloatCompare { .. }
            | Self::ScalarRepresentationView { .. }
            | Self::ScalarSelect { .. }
            | Self::ScalarClassify { .. }
            | Self::ScalarDeclassify { .. }
            | Self::IeeeFloatClassify { .. }
            | Self::ProgramImageAddress { .. }
            | Self::MachineAddress { .. }
            | Self::NearestIeeeFloatArithmetic { .. }
            | Self::PrimitiveLocalStore { .. }
            | Self::ObserveStorageLocation { .. }
            | Self::PrimitiveScalarRead { .. }
            | Self::StructuralCaseMembership { .. }
            | Self::StructuralScalarFieldRead { .. }
            | Self::StructuralLeafCopy { .. }
            | Self::StoreStructuralField { .. }
            | Self::StructuralByteSequenceFieldRead { .. }
            | Self::StructuralByteSequenceFieldLength { .. }
            | Self::ScalarDefinition { .. }
            | Self::ByteSequenceStore { .. }
            | Self::StructuralByteSequenceFieldStore { .. }
            | Self::StructuralByteViewFieldStore { .. }
            | Self::StructuralByteSequenceFieldByteStore { .. }
            | Self::ByteSequenceSubslice { .. }
            | Self::EstablishElementView { .. }
            | Self::ElementViewSubslice { .. }
            | Self::ByteSequenceWrite { .. }
            | Self::ElementViewWrite { .. }
            | Self::EstablishByteSequenceLiteral { .. }
            | Self::IntegerConstant { .. }
            | Self::WideIntegerConstant { .. }
            | Self::BooleanConstant { .. }
            | Self::WriteOnlyPrimitiveStore { .. }
            | Self::StructuralScalarFieldStore { .. }
            | Self::IeeeFloatConstant { .. }
            | Self::DecomposeStructuralValue { .. }
            | Self::EstablishTrivialAffineLocal { .. }
            | Self::EstablishZeroedStructural { .. }
            | Self::EstablishStructuralLocal { .. }
            | Self::EstablishRecord { .. }
            | Self::EstablishAccessReference { .. }
            | Self::BorrowAt { .. }
            | Self::UpgradeMutability { .. }
            | Self::EstablishReference { .. }
            | Self::ElementViewFixedArray { .. }
            | Self::ReleaseReference { .. }
            | Self::CleanupCall { .. }
            | Self::Call { .. }
            | Self::PackedIntegerUnary { .. }
            | Self::PackedIntegerBinary { .. }
            | Self::PackedFloatUnary { .. }
            | Self::PackedFloatBinary { .. }
            | Self::PackedIntegerTernary { .. }
            | Self::PackedFloatTernary { .. }
            | Self::EstablishScalarArray { .. }
            | Self::EstablishStructuralArray { .. }
            | Self::EstablishCase { .. }
            | Self::NormalizedForeignCall { .. }
            | Self::PortWrite { .. }
            | Self::ActivateTaskRegister { .. }
            | Self::ReloadSegmentDescriptors { .. }
            | Self::ReadSegmentSelector { .. }
            | Self::ReadTaskRegister { .. }
            | Self::GlobalDescriptorTable { .. }
            | Self::FxState { .. }
            | Self::RegisterAccess { .. }
            | Self::BoundarySettlement { .. }
            | Self::Continue { .. }
            | Self::Return { .. } => {
                let (producer, home) = self.structural_result_home()?;
                let (origin, result) = home.operation_result()?;
                // Classification uses the classifying operation's identity
                // even when the home records a different operation.
                (origin == producer || matches!(self, Self::IeeeFloatClassify { .. }))
                    .then_some((producer, result))
            }
        }
    }

    pub fn structural_result_home(
        &self,
    ) -> Option<(OperationId, &TargetStructuralHomeRequirement)> {
        match self {
            Self::AccessorScalarAccess {
                psi_operation,
                transfer:
                    crate::storage::AccessorTransfer::Structural {
                        displaced: Some(home),
                        ..
                    },
                ..
            }
            | Self::AtomicAccess {
                psi_operation,
                outcome_home: Some(home),
                ..
            } => Some((*psi_operation, home)),
            Self::IeeeFloatClassify {
                psi_operation,
                result_home,
                ..
            }
            | Self::StructuralLeafCopy {
                psi_operation,
                result_home,
                ..
            }
            | Self::EstablishZeroedStructural {
                psi_operation,
                result_home,
                ..
            }
            | Self::EstablishStructuralLocal {
                psi_operation,
                result_home,
                ..
            }
            | Self::EstablishNativeCodeLayout {
                psi_operation,
                result_home,
                ..
            }
            | Self::EstablishRecord {
                psi_operation,
                result_home,
                ..
            }
            | Self::BorrowAt {
                psi_operation,
                result_home,
                ..
            }
            | Self::UpgradeMutability {
                psi_operation,
                result_home,
                ..
            }
            | Self::EstablishReference {
                psi_operation,
                result_home,
                ..
            }
            | Self::EstablishAccessReference {
                psi_operation,
                result_home,
                ..
            }
            | Self::ElementViewFixedArray {
                psi_operation,
                result_home,
                ..
            }
            | Self::EstablishActivationClaim {
                psi_operation,
                result_home,
                ..
            }
            | Self::SplitActivationClaim {
                psi_operation,
                result_home,
                ..
            }
            | Self::MergeActivationClaim {
                psi_operation,
                result_home,
                ..
            }
            | Self::CoreResidentStore {
                psi_operation,
                result_home,
                ..
            }
            | Self::CoreResidentLoad {
                psi_operation,
                result_home,
                ..
            }
            | Self::CoreResidentProject {
                psi_operation,
                result_home,
                ..
            }
            | Self::StaticInterrupt {
                psi_operation,
                result_home: Some(result_home),
                ..
            }
            | Self::AccessLifecycle {
                psi_operation,
                result_home,
                ..
            }
            | Self::PackedIntegerUnary {
                psi_operation,
                result_home,
                ..
            }
            | Self::PackedIntegerBinary {
                psi_operation,
                result_home,
                ..
            }
            | Self::PackedFloatUnary {
                psi_operation,
                result_home,
                ..
            }
            | Self::PackedFloatBinary {
                psi_operation,
                result_home,
                ..
            }
            | Self::PackedIntegerTernary {
                psi_operation,
                result_home,
                ..
            }
            | Self::PackedFloatTernary {
                psi_operation,
                result_home,
                ..
            }
            | Self::EstablishScalarArray {
                psi_operation,
                result_home,
                ..
            }
            | Self::EstablishStructuralArray {
                psi_operation,
                result_home,
                ..
            }
            | Self::EstablishCase {
                psi_operation,
                result_home,
                ..
            } => Some((*psi_operation, result_home)),
            Self::Call {
                psi_operation,
                result: crate::TargetCallResult::Structural(contract),
                ..
            } => contract
                .result_home
                .as_ref()
                .map(|home| (*psi_operation, home)),
            Self::BoundarySettlement {
                psi_operation,
                result,
                ..
            }
            | Self::NormalizedForeignCall {
                psi_operation,
                result,
                ..
            } => result.structural_home().map(|home| (*psi_operation, home)),
            Self::InstallStaticInterrupt { .. }
            | Self::StaticInterrupt { .. }
            | Self::ReleaseActivationClaim { .. }
            | Self::AccessorScalarAccess { .. }
            | Self::AtomicFence { .. }
            | Self::SelectMachine { .. }
            | Self::FloatResultPolicy { .. }
            | Self::AtomicAccess { .. }
            | Self::IeeeFloatCompare { .. }
            | Self::ScalarRepresentationView { .. }
            | Self::ScalarSelect { .. }
            | Self::ScalarClassify { .. }
            | Self::ScalarDeclassify { .. }
            | Self::ProgramImageAddress { .. }
            | Self::MachineAddress { .. }
            | Self::NearestIeeeFloatArithmetic { .. }
            | Self::EstablishPrimitiveLocal { .. }
            | Self::PrimitiveLocalStore { .. }
            | Self::ObserveStorageLocation { .. }
            | Self::PrimitiveScalarRead { .. }
            | Self::StructuralCaseMembership { .. }
            | Self::StructuralScalarFieldRead { .. }
            | Self::StoreStructuralField { .. }
            | Self::StructuralByteSequenceFieldRead { .. }
            | Self::StructuralByteSequenceFieldLength { .. }
            | Self::ScalarDefinition { .. }
            | Self::ByteSequenceStore { .. }
            | Self::StructuralByteSequenceFieldStore { .. }
            | Self::StructuralByteViewFieldStore { .. }
            | Self::StructuralByteSequenceFieldByteStore { .. }
            | Self::ByteSequenceSubslice { .. }
            | Self::EstablishElementView { .. }
            | Self::ElementViewSubslice { .. }
            | Self::ByteSequenceWrite { .. }
            | Self::ElementViewWrite { .. }
            | Self::EstablishByteSequenceConcatenation { .. }
            | Self::EstablishByteSequenceLiteral { .. }
            | Self::IntegerConstant { .. }
            | Self::WideIntegerConstant { .. }
            | Self::BooleanConstant { .. }
            | Self::WriteOnlyPrimitiveStore { .. }
            | Self::StructuralScalarFieldStore { .. }
            | Self::IeeeFloatConstant { .. }
            | Self::DecomposeStructuralValue { .. }
            | Self::EstablishTrivialAffineLocal { .. }
            | Self::ReleaseReference { .. }
            | Self::CleanupCall { .. }
            | Self::Call { .. }
            | Self::PortWrite { .. }
            | Self::ActivateTaskRegister { .. }
            | Self::ReloadSegmentDescriptors { .. }
            | Self::ReadSegmentSelector { .. }
            | Self::ReadTaskRegister { .. }
            | Self::GlobalDescriptorTable { .. }
            | Self::FxState { .. }
            | Self::RegisterAccess { .. }
            | Self::Continue { .. }
            | Self::Return { .. } => None,
        }
    }
}
