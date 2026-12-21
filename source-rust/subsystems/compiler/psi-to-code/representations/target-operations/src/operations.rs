// Ordered nonterminal target instructions (`TargetInstruction`, `TargetUnitOperation`) and
// producer/result-home queries used by legalization and home assignment.

use crate::{
    BoundaryByteSequenceArgument, BoundaryExecutionBinding, BoundaryRealization,
    BoundaryScalarArgument, ExternalExecutionBinding, NormalizedForeignCallBinding,
    NormalizedForeignScalarArgument, NormalizedForeignStructuralArgument, TargetBoundaryResult,
    TargetStructuralArgument, TargetStructuralHomeRequirement, TargetUnitScalarArgumentSource,
    TargetUnitScalarCallArgument, TargetUnitScalarHomeRequirement,
    TargetUnitWriteOnlyPrimitiveStoreSource,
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
        arguments: Vec<StructuralArgument>,
        indices: Vec<Vec<TargetStructuralRuntimeIndex>>,
        calls: [TargetInstallationCall; 2],
        result_home: TargetUnitScalarHomeRequirement,
    },
    StaticInterrupt {
        psi_operation: OperationId,
        boundary: BoundaryMachineId,
        operation: language_core::static_interrupts::StaticInterruptOperation,
        token: StructuralArgument,
        indices: Vec<TargetStructuralRuntimeIndex>,
        result_home: Option<TargetStructuralHomeRequirement>,
    },
    AccessLifecycle {
        psi_operation: OperationId,
        boundary: BoundaryMachineId,
        operands: operation_operands::access_lifecycles::AccessLifecycleOperands,
        indices: Vec<TargetStructuralRuntimeIndex>,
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
    SplitRun {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        source: StructuralArgument,
        cut: TargetUnitScalarArgumentSource,
        source_base_offset: u32,
        source_length_offset: u32,
        source_count_offset: u32,
        left_base_offset: u32,
        left_length_offset: u32,
        left_count_offset: u32,
        right_base_offset: u32,
        right_length_offset: u32,
        right_count_offset: u32,
        result_byte_size: u32,
        result_alignment: u32,
    },
    MergeRun {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        left: StructuralArgument,
        right: StructuralArgument,
        left_base_offset: u32,
        left_length_offset: u32,
        left_count_offset: u32,
        right_base_offset: u32,
        right_length_offset: u32,
        right_count_offset: u32,
        result_base_offset: u32,
        result_length_offset: u32,
        result_count_offset: u32,
        result_byte_size: u32,
        result_alignment: u32,
    },
    InitializeByteRun {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        source: StructuralArgument,
        source_base_offset: u32,
        source_length_offset: u32,
        result_base_offset: u32,
        result_length_offset: u32,
        result_count_offset: u32,
        result_byte_size: u32,
        result_alignment: u32,
        element_layout: Option<(u64, u32)>,
    },
    EstablishRunSlice {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        source: StructuralArgument,
        source_pointer_offsets: Vec<u32>,
        source_base_offset: u32,
        source_count_offset: u32,
        result_byte_size: u32,
        result_alignment: u32,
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
        realization: crate::AccessorScalarAccessRealization,
        location: StructuralArgument,
        indices: Vec<TargetStructuralRuntimeIndex>,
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
        indices: Vec<TargetStructuralRuntimeIndex>,
        // Storage width already established from the closed logical cell.
        // AtomicBool's byte carrier need not occur as a source integer type.
        scalar_type: ClosedIntegerType,
        field_byte_offset: u32,
        event: terminal_psi::AtomicAccessEvent,
        operands: Vec<TargetUnitScalarArgumentSource>,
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
        arguments: Vec<TargetUnitScalarArgumentSource>,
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
        path: Vec<StructuralPathSegment>,
        indices: Vec<TargetStructuralRuntimeIndex>,
    },
    PrimitiveScalarRead {
        /// Type of the stored scalar before a dependent callable field is opened.
        storage_scalar: semantic_vocabulary::ScalarType,
        psi_operation: OperationId,
        result: AbstractResult,
        source: PlaceId,
        path: Vec<StructuralPathSegment>,
        indices: Vec<TargetStructuralRuntimeIndex>,
    },
    StructuralCaseMembership {
        psi_operation: OperationId,
        result: AbstractResult,
        source: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        tag_byte_offset: u32,
        tag_byte_size: u8,
        discriminant: calling_conventions::SumDiscriminantEncoding,
        case: semantic_vocabulary::StructuralCaseId,
        case_tag: u64,
        indices: Vec<TargetStructuralRuntimeIndex>,
        /// Pointer words crossed before the tag load, in chase order.
        pointer_slots: Vec<crate::TargetCasePointerSlot>,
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
        indices: Vec<TargetStructuralRuntimeIndex>,
    },
    StoreStructuralField {
        streaming: bool,
        psi_operation: OperationId,
        destination: operation_operands::structural_stores::StructuralWindowRoot,
        path: Vec<StructuralPathSegment>,
        field: Option<StructuralFieldId>,
        value: PlaceId,
        /// Declared type of the owned value written into the field. Selection
        /// derives the store's shape from it through the shared type catalog.
        value_type: semantic_vocabulary::StructuralTypeId,
        byte_offset: u32,
        indices: Vec<TargetStructuralRuntimeIndex>,
    },
    StructuralByteSequenceFieldRead {
        psi_operation: OperationId,
        result: AbstractResult,
        source: StructuralArgument,
        field: StructuralFieldId,
        index: TargetUnitScalarArgumentSource,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
        indices: Vec<TargetStructuralRuntimeIndex>,
    },
    StructuralByteSequenceFieldLength {
        psi_operation: OperationId,
        result: AbstractResult,
        source: StructuralArgument,
        field: StructuralFieldId,
        indices: Vec<TargetStructuralRuntimeIndex>,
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
        indices: Vec<TargetStructuralRuntimeIndex>,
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
        indices: Vec<crate::TargetStructuralRuntimeIndex>,
        index: TargetUnitScalarArgumentSource,
        value: TargetUnitScalarArgumentSource,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
    },
    ElementViewWrite {
        path: Vec<terminal_psi::StructuralPathSegment>,
        psi_operation: OperationId,
        destination: terminal_psi::StructuralArgument,
        indices: Vec<crate::TargetStructuralRuntimeIndex>,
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
        bytes: Vec<u8>,
        qualifications: Vec<semantic_vocabulary::StructuralDomainId>,
    },
    IntegerConstant {
        psi_operation: OperationId,
        result: ValueId,
        scalar_type: IntegerType,
        value: IntegerValue,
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
        path: Vec<StructuralPathSegment>,
        destination_type: StructuralTypeDeclaration,
        destination_storage: crate::TargetStructuralArgumentSource,
        source: TargetUnitWriteOnlyPrimitiveStoreSource,
        /// Offset of the leaf in the backing reached by the path.
        byte_offset: u32,
        byte_size: u32,
        indices: Vec<TargetStructuralRuntimeIndex>,
    },
    StructuralScalarFieldStore {
        psi_operation: OperationId,
        destination: operation_operands::structural_stores::StructuralScalarStoreDestination,
        path: Vec<StructuralPathSegment>,
        field: StructuralFieldId,
        storage_scalar: semantic_vocabulary::ScalarType,
        destination_storage: crate::TargetStructuralArgumentSource,
        field_byte_offset: u32,
        /// Exact physical write envelope, not the semantic register width.
        field_byte_size: u32,
        source: TargetUnitScalarArgumentSource,
        indices: Vec<TargetStructuralRuntimeIndex>,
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
        fields: Vec<terminal_psi::RecordFieldInitializer>,
    },
    EstablishAccessReference {
        psi_operation: OperationId,
        result_home: crate::TargetStructuralHomeRequirement,
        source: StructuralArgument,
        correspondence: operation_operands::access_references::AccessReferenceBacking,
        indices: Vec<TargetStructuralRuntimeIndex>,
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
        indices: Vec<TargetStructuralRuntimeIndex>,
    },
    EstablishReference {
        psi_operation: OperationId,
        result_home: crate::TargetStructuralHomeRequirement,
        source: StructuralArgument,
        storage: Option<terminal_psi::ReferenceStorageView>,
        indices: Vec<TargetStructuralRuntimeIndex>,
    },
    /// A shared `[T; extent]` reference to the whole window of a measured
    /// element or byte view; its native value addresses the view's payload.
    ElementViewFixedArray {
        psi_operation: OperationId,
        result_home: crate::TargetStructuralHomeRequirement,
        source: StructuralArgument,
        indices: Vec<TargetStructuralRuntimeIndex>,
        length: ValueId,
        extent: u64,
        obligation: semantic_vocabulary::ObligationId,
    },
    ReleaseReference {
        psi_operation: OperationId,
        source: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
    },
    CleanupCall {
        owner: crate::CallSiteOwner,
        callee: MachineId,
        call_plan: CallPlan,
        arguments: Vec<TargetStructuralArgument>,
        claim_transfers: Vec<ClaimTransfer>,
        // Exact source-checked prerequisites authenticated at native receiving.
        requirement_obligations: Vec<semantic_vocabulary::ObligationId>,
    },
    Call {
        origin: NativeCallOrigin,
        psi_operation: OperationId,
        suspension_crossing: Option<semantic_vocabulary::SuspensionCrossingId>,
        target: crate::NativeCallTarget,
        call_plan: CallPlan,
        result: crate::TargetCallResult,
        scalar_arguments: Vec<TargetUnitScalarCallArgument>,
        arguments: Vec<TargetStructuralArgument>,
        access_bindings: Vec<crate::TargetAccessCallBinding>,
        claim_transfers: Vec<ClaimTransfer>,
        requirement_obligations: Vec<semantic_vocabulary::ObligationId>,
        crash_continuations: Vec<CrashRouteBucket>,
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
        elements: Vec<ValueId>,
        storage: calling_conventions::terminal_layout::ScalarArrayStorage,
    },
    EstablishStructuralArray {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        elements: Vec<terminal_psi::StructuralArgument>,
    },
    EstablishCase {
        psi_operation: OperationId,
        result_home: TargetStructuralHomeRequirement,
        result_case: semantic_vocabulary::StructuralCaseId,
        fields: Vec<terminal_psi::RecordFieldInitializer>,
    },
    NormalizedForeignCall {
        psi_operation: OperationId,
        suspension_crossing: Option<semantic_vocabulary::SuspensionCrossingId>,
        boundary: BoundaryMachineId,
        provider_execution: ExternalExecutionBinding,
        binding: NormalizedForeignCallBinding,
        scalar_arguments: Vec<NormalizedForeignScalarArgument>,
        structural_arguments: Vec<NormalizedForeignStructuralArgument>,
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
        indices: [Vec<TargetStructuralRuntimeIndex>; 3],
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
        indices: [Vec<TargetStructuralRuntimeIndex>; 2],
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
        indices: Vec<TargetStructuralRuntimeIndex>,
    },
    FxState {
        psi_operation: OperationId,
        operation: terminal_psi::FxStateOperation,
        source: terminal_psi::StructuralArgument,
        indices: Vec<TargetStructuralRuntimeIndex>,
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
        scalar_arguments: Vec<BoundaryScalarArgument>,
        runtime_scalar_arguments: Vec<TargetUnitScalarCallArgument>,
        arguments: Vec<StructuralArgument>,
        byte_sequence_arguments: Vec<BoundaryByteSequenceArgument>,
        completion_claim_sources: Vec<CompletionClaimSource>,
        completion_receipts: Vec<CompletionReceipt>,
    },
    Continue {
        psi_edge: EdgeId,
        source_block: BlockId,
        target_block: BlockId,
        bindings: Vec<operation_operands::values::ValueBinding>,
        cleanup_actions: Vec<TerminalAffineCleanupAction>,
    },
    Return {
        psi_edge: EdgeId,
        cleanup_actions: Vec<TerminalAffineCleanupAction>,
    },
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
            }
            | Self::Call {
                psi_operation,
                result: crate::TargetCallResult::Structural { result, .. },
                ..
            } => Some((*psi_operation, result)),
            Self::InstallStaticInterrupt { .. }
            | Self::StaticInterrupt { .. }
            | Self::AccessLifecycle { .. }
            | Self::EstablishActivationClaim { .. }
            | Self::ReleaseActivationClaim { .. }
            | Self::SplitActivationClaim { .. }
            | Self::MergeActivationClaim { .. }
            | Self::SplitRun { .. }
            | Self::MergeRun { .. }
            | Self::InitializeByteRun { .. }
            | Self::EstablishRunSlice { .. }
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
            | Self::SplitRun {
                psi_operation,
                result_home,
                ..
            }
            | Self::MergeRun {
                psi_operation,
                result_home,
                ..
            }
            | Self::InitializeByteRun {
                psi_operation,
                result_home,
                ..
            }
            | Self::EstablishRunSlice {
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
            }
            | Self::Call {
                psi_operation,
                result:
                    crate::TargetCallResult::Structural {
                        result_home: Some(result_home),
                        ..
                    },
                ..
            } => Some((*psi_operation, result_home)),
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
