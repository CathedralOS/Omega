// We define the `AbstractOperation` enum, its structural result role table,
// its declaration-order field and structural-path visitors, and pattern macros
// shared across lowering and verification.

use crate::{
    AbstractAtomicEvent, AbstractBoundaryResult, AbstractCallTarget, AbstractResult,
    AbstractStructuralBinding, AbstractStructuralCallResult, AbstractStructuralCaseSuccessor,
    AbstractSuccessor, AtomicResidencyEdge, CompletionClaimSource, IntegerArithmetic, ValueBinding,
};
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, ClaimId, EdgeId, IeeeFloatFormat, IeeeFloatValue, IntegerType,
    IntegerValue, MachineId, OperationId, PlaceId, ScalarType, ServiceId, StructuralCaseId,
    ValueId,
};
use terminal_psi::{
    ClaimTransfer, CompletionReceipt, CrashCause, CrashRouteBucket, StructuralArgument,
    StructuralOperationResult as OperationResult, StructuralPathSegment,
    StructuralPlaceDeclaration as PlaceDeclaration, StructuralResultClaimBinding,
    StructuralTypeDeclaration, TerminalAffineCleanupAction as CleanupAction,
};

/// Type compatibility and stored borrows for an indirect call through an opened package.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenedPackageCall {
    pub admitted_contracts: Vec<semantic_vocabulary::CallableContractId>,
    /// A dependent argument retains its complete owned carrier type or the
    /// referent type stored behind a borrowed package field.
    pub stored_arguments: Vec<(usize, semantic_vocabulary::StructuralTypeId)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StructuralStorageDeclaration {
    pub place: PlaceId,
    pub structural_type: semantic_vocabulary::StructuralTypeId,
    pub access: terminal_psi::StructuralAccess,
    pub multiplicity: terminal_psi::StructuralMultiplicity,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StructuralResultRole {
    OwnedValue, // Completed value owns its carrier; contained loans remain separate.
    PrimitiveLocalStorage, // Activation-local primitive storage supplies loans, never owned escape.
    ViewRecipe, // View retains a checked source recipe, not initialized descriptor words.
}

#[derive(Debug, Clone, Copy)]
pub struct StructuralResultMetadata<'operation> {
    pub operation: OperationId,
    pub result: &'operation OperationResult,
    pub role: StructuralResultRole,
}

#[derive(Clone, Copy)]
pub struct ModuleInvocation<'a> {
    pub site: semantic_vocabulary::InvocationSite,
    pub callee: MachineId,
    pub arguments: &'a [ValueId],
    pub structural_arguments: &'a [StructuralArgument],
    pub claim_transfers: &'a [ClaimTransfer],
    pub requirement_obligations: &'a [semantic_vocabulary::ObligationId],
    pub crash_continuations: &'a [CrashRouteBucket],
}

// Operation identities distinguish the variant and visit its operands in declaration
// order. Generate the traversal beside the enum so a new operand always participates.
macro_rules! define_abstract_operations {
    ($($(#[$variant_attr:meta])* $variant:ident { $($(#[$field_attr:meta])* $field:ident: $ty:ty),* $(,)? }),+ $(,)?) => {
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub enum AbstractOperation {
            $($(#[$variant_attr])* $variant { $($(#[$field_attr])* $field: $ty),* }),+
        }

        /// Pass the variant tag and every borrowed field to the caller's macro.
        #[macro_export]
        macro_rules! visit_abstract_operation_fields {
            ($operation:expr, $visit:ident) => {{
                #[repr(u8)]
                enum OperationTag { $($variant),+ }
                match $operation {
                    $($crate::AbstractOperation::$variant { $($field),* } =>
                        $visit!(OperationTag::$variant as u8 $(, $field)*)),+
                }
            }};
        }
    };
}

define_abstract_operations! {
    EstablishActivationClaim {
        psi_operation: OperationId,
        result: OperationResult,
        bound: u64,
        committed: ValueId,
        backing_type: semantic_vocabulary::StructuralTypeId,
        established_case: StructuralCaseId,
        rejected_case: StructuralCaseId,
    },
    ReleaseActivationClaim {
        psi_operation: OperationId,
        source: StructuralArgument,
        claim: ClaimId,
    },
    SplitActivationClaim {
        psi_operation: OperationId,
        result: OperationResult,
        source: StructuralArgument,
        claim: ClaimId,
        bound_at: u64,
        committed_at: ValueId,
        covered_case: StructuralCaseId,
        rejected_case: StructuralCaseId,
    },
    MergeActivationClaim {
        psi_operation: OperationId,
        result: OperationResult,
        lower: StructuralArgument,
        upper: StructuralArgument,
        lower_claim: ClaimId,
        upper_claim: ClaimId,
        covered_case: StructuralCaseId,
        rejected_case: StructuralCaseId,
    },
    EstablishNativeCodeLayout {
        psi_operation: OperationId,
        result: OperationResult,
        machine: semantic_vocabulary::MachineId,
    },
    MachineAddress {
        psi_operation: OperationId,
        result: AbstractResult,
        machine: semantic_vocabulary::MachineId,
    },
    ActivateTaskRegister {
        psi_operation: OperationId,
        service: ServiceId,
        result: AbstractResult,
        entries: u16,
        gdt: StructuralArgument,
        task_state: StructuralArgument,
        selector: ValueId,
        scratch: StructuralArgument,
    },
    ReloadSegmentDescriptors {
        psi_operation: OperationId,
        service: ServiceId,
        result: AbstractResult,
        entries: u16,
        kind: terminal_psi::SegmentReload,
        gdt: StructuralArgument,
        selector: ValueId,
        scratch: StructuralArgument,
    },
    ReadSegmentSelector {
        psi_operation: OperationId,
        service: ServiceId,
        register: terminal_psi::SegmentRegister,
        result: AbstractResult,
    },
    ReadTaskRegister {
        psi_operation: OperationId,
        service: ServiceId,
        result: AbstractResult,
    },
    GlobalDescriptorTable {
        psi_operation: OperationId,
        service: ServiceId,
        operation: terminal_psi::GlobalDescriptorTableOperation,
        source: StructuralArgument,
    },
    FxState {
        psi_operation: OperationId,
        operation: terminal_psi::FxStateOperation,
        source: StructuralArgument,
    },
    ObserveStorageLocation {
        query: terminal_psi::StorageLocationQuery,
        psi_operation: OperationId,
        result: AbstractResult,
        source: PlaceId,
        path: Vec<StructuralPathSegment>,
    },
    EstablishScalarArray {
        psi_operation: OperationId,
        result: OperationResult,
        elements: Vec<ValueId>,
    },
    EstablishStructuralArray {
        psi_operation: OperationId,
        result: OperationResult,
        elements: Vec<StructuralArgument>,
    },
    EstablishPrimitiveLocal {
        psi_operation: OperationId,
        result: OperationResult,
        value: AbstractResult,
        range_obligation: Option<semantic_vocabulary::ObligationId>,
    },
    PrimitiveLocalStore {
        psi_operation: OperationId,
        destination: PlaceId,
        value: AbstractResult,
    },
    PrimitiveScalarRead {
        /// Type of the stored scalar before a dependent callable field is opened.
        storage_scalar: semantic_vocabulary::ScalarType,
        psi_operation: OperationId,
        result: AbstractResult,
        source: PlaceId,
        path: Vec<StructuralPathSegment>,
    },
    StructuralCaseMembership {
        psi_operation: OperationId,
        result: AbstractResult,
        source: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        case: StructuralCaseId,
    },
    ByteSequenceSubslice {
        psi_operation: OperationId,
        result: OperationResult,
        source: StructuralArgument,
        start: ValueId,
        end: ValueId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
    },
    ByteSequenceRead {
        psi_operation: OperationId,
        result: AbstractResult,
        source: terminal_psi::StructuralArgument,
        index: ValueId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
    },
    ByteSequencePredicate {
        psi_operation: OperationId,
        result: AbstractResult,
        operand: terminal_psi::control_flow::ByteSequenceOperand,
        predicate: terminal_psi::ByteSequencePredicate,
    },
    ByteSequenceEqual {
        psi_operation: OperationId,
        result: AbstractResult,
        left: terminal_psi::control_flow::ByteSequenceOperand,
        right: terminal_psi::control_flow::ByteSequenceOperand,
    },
    ByteSequenceWrite {
        psi_operation: OperationId,
        destination: terminal_psi::StructuralArgument,
        index: ValueId,
        value: ValueId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
    },
    StructuralByteSequenceFieldByteStore {
        psi_operation: OperationId,
        destination: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        field: semantic_vocabulary::StructuralFieldId,
        index: ValueId,
        value: ValueId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
    },
    ByteSequenceStore {
        psi_operation: OperationId,
        destination: PlaceId,
        source: PlaceId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
    },
    StructuralByteSequenceFieldStore {
        psi_operation: OperationId,
        destination: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        field: semantic_vocabulary::StructuralFieldId,
        source: PlaceId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
    },
    StructuralByteViewFieldStore {
        psi_operation: OperationId,
        destination: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        field: Option<semantic_vocabulary::StructuralFieldId>,
        source: PlaceId,
        predicate_obligation: Option<semantic_vocabulary::ObligationId>,
    },
    StructuralByteSequenceFieldRead {
        psi_operation: OperationId,
        result: AbstractResult,
        source: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        field: semantic_vocabulary::StructuralFieldId,
        index: ValueId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
    },
    StructuralByteSequenceFieldLength {
        psi_operation: OperationId,
        result: AbstractResult,
        source: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        field: semantic_vocabulary::StructuralFieldId,
    },
    ByteSequenceLength {
        psi_operation: OperationId,
        result: AbstractResult,
        source: StructuralArgument,
    },
    EstablishElementView {
        psi_operation: OperationId,
        result: OperationResult,
        destination: PlaceId,
        source: StructuralArgument,
        element: semantic_vocabulary::StructuralTypeId,
        region: terminal_psi::ElementViewRegion,
    },
    ElementViewLength {
        psi_operation: OperationId,
        result: AbstractResult,
        source: StructuralArgument,
    },
    ElementViewRead {
        psi_operation: OperationId,
        result: AbstractResult,
        source: StructuralArgument,
        index: ValueId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
        path: Vec<terminal_psi::StructuralPathSegment>,
    },
    ElementViewWrite {
        path: Vec<terminal_psi::StructuralPathSegment>,
        psi_operation: OperationId,
        destination: StructuralArgument,
        index: ValueId,
        value: ValueId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
    },
    ElementViewSubslice {
        psi_operation: OperationId,
        result: OperationResult,
        source: StructuralArgument,
        start: ValueId,
        end: ValueId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
    },
    /// A shared reference to a view's whole window as `[T; extent]`.
    ElementViewFixedArray {
        psi_operation: OperationId,
        result: OperationResult,
        source: StructuralArgument,
        length: ValueId,
        extent: u64,
        obligation: semantic_vocabulary::ObligationId,
    },
    WriteOnlyPrimitiveStore {
        psi_operation: OperationId,
        destination: super::StructuralScalarStoreDestination,
        path: Vec<StructuralPathSegment>,
        value: AbstractResult,
        range_obligation: Option<semantic_vocabulary::ObligationId>,
    },
    StructuralScalarFieldStore {
        psi_operation: OperationId,
        destination: super::StructuralScalarStoreDestination,
        path: Vec<StructuralPathSegment>,
        field: semantic_vocabulary::StructuralFieldId,
        /// The source checker's opened callable contract at this exact field write.
        opened_callable: Option<semantic_vocabulary::CallableContractId>,
        value: AbstractResult,
        range_obligation: Option<semantic_vocabulary::ObligationId>,
    },
    MoveStructuralField {
        psi_operation: OperationId,
        result: OperationResult,
        source: super::StructuralScalarStoreDestination,
        path: Vec<StructuralPathSegment>,
        field: Option<semantic_vocabulary::StructuralFieldId>,
    },
    MoveStructuralValue {
        psi_operation: OperationId,
        result: OperationResult,
        source: StructuralArgument,
        // The declaration that stores this field when its checked opening gives the move a fresh type.
        package_storage_type: Option<semantic_vocabulary::StructuralTypeId>,
        // True only when lowered from a checked `OperationKind::ReclassifyStorage`.
        reclassify_storage: bool,
    },
    DecomposeStructuralValue {
        psi_operation: OperationId,
        subject: StructuralArgument,
    },
    TransformContent {
        psi_operation: OperationId,
        result: OperationResult,
        source: StructuralArgument,
        parents: Vec<StructuralArgument>,
        derivations: Vec<terminal_psi::ContentTransformationDerivation>,
    },
    PackedIntegerUnary {
        psi_operation: OperationId,
        result: OperationResult,
        operation: semantic_vocabulary::PackedIntegerUnaryOperation,
        source: StructuralArgument,
    },
    PackedIntegerBinary {
        psi_operation: OperationId,
        result: OperationResult,
        operation: semantic_vocabulary::PackedIntegerBinaryOperation,
        left: StructuralArgument,
        right: StructuralArgument,
    },
    PackedFloatUnary {
        psi_operation: OperationId,
        result: OperationResult,
        operation: semantic_vocabulary::PackedFloatUnaryOperation,
        source: StructuralArgument,
    },
    PackedFloatBinary {
        psi_operation: OperationId,
        result: OperationResult,
        operation: semantic_vocabulary::PackedFloatBinaryOperation,
        left: StructuralArgument,
        right: StructuralArgument,
    },
    PackedIntegerTernary {
        psi_operation: OperationId,
        result: OperationResult,
        operation: semantic_vocabulary::PackedIntegerTernaryOperation,
        a: StructuralArgument,
        b: StructuralArgument,
        c: StructuralArgument,
    },
    PackedFloatTernary {
        psi_operation: OperationId,
        result: OperationResult,
        operation: semantic_vocabulary::PackedFloatTernaryOperation,
        a: StructuralArgument,
        b: StructuralArgument,
        c: StructuralArgument,
    },
    StructuralLeafCopy {
        psi_operation: OperationId,
        result: OperationResult,
        source: PlaceId,
        path: super::StructuralCopyPath,
        // The declaration that stores this field when its checked opening gives the copy a fresh type.
        package_storage_type: Option<semantic_vocabulary::StructuralTypeId>,
    },
    StoreStructuralField {
        streaming: bool,
        disposition: terminal_psi::StructuralStoreDisposition,
        psi_operation: OperationId,
        destination: super::StructuralScalarStoreDestination,
        path: Vec<StructuralPathSegment>,
        field: Option<semantic_vocabulary::StructuralFieldId>,
        value: StructuralArgument,
        // The replacement type established by the destination's live package opening.
        opened_value_type: Option<semantic_vocabulary::StructuralTypeId>,
    },
    AtomicEvent {
        psi_operation: OperationId,
        event: AbstractAtomicEvent,
        resident_obligation: Option<semantic_vocabulary::ObligationId>, // Distinct atomic resident establishment retained through refinements.
        reads_from: Option<AtomicResidencyEdge>,
        modification_after: Option<AtomicResidencyEdge>,
    },
    EstablishCase {
        psi_operation: OperationId,
        result: OperationResult,
        result_case: StructuralCaseId,
        fields: Vec<terminal_psi::RecordFieldInitializer>,
    },
    EstablishByteSequenceConcatenation {
        psi_operation: OperationId,
        result: OperationResult,
        left: terminal_psi::control_flow::ByteSequenceOperand,
        right: terminal_psi::control_flow::ByteSequenceOperand,
        capacity_obligation: semantic_vocabulary::ObligationId,
    },
    EstablishByteSequenceLiteral {
        psi_operation: OperationId,
        place: PlaceDeclaration,
        structural_type: StructuralTypeDeclaration,
        bytes: Vec<u8>,
        qualifications: Vec<semantic_vocabulary::StructuralDomainId>, // Domain memberships the verified literal mints onto its destination.
    },
    EstablishTrivialAffineLocal {
        psi_operation: OperationId,
        place: PlaceDeclaration,
        structural_type: StructuralTypeDeclaration,
    },
    EstablishZeroedStructural {
        psi_operation: OperationId,
        result: OperationResult,
    },
    EstablishStructuralLocal {
        psi_operation: OperationId,
        result: OperationResult,
    },
    EstablishRecord {
        psi_operation: OperationId,
        result: OperationResult,
        instantiated: operation_operands::structural_stores::InstantiatedFieldTypes,
        fields: Vec<terminal_psi::RecordFieldInitializer>,
    },
    CallStructural {
        psi_operation: OperationId,
        suspension_crossing: Option<semantic_vocabulary::SuspensionCrossingId>,
        callee: AbstractCallTarget,
        opening: Option<OpenedPackageCall>,
        arguments: Vec<ValueId>, // Runtime scalar arguments in exact Terminal call order.
        structural_arguments: Vec<StructuralArgument>,
        claim_transfers: Vec<ClaimTransfer>,
        result: AbstractStructuralCallResult,
        requirement_obligations: Vec<semantic_vocabulary::ObligationId>,
        crash_continuations: Vec<CrashRouteBucket>,
    },
    SelectMachine {
        psi_operation: OperationId,
        result: AbstractResult,
        descriptor: semantic_vocabulary::MachineDescriptorId,
    },
    BoundaryCall {
        psi_operation: OperationId,
        suspension_crossing: Option<semantic_vocabulary::SuspensionCrossingId>,
        result: AbstractBoundaryResult,
        boundary: BoundaryMachineId,
        arguments: Vec<ValueId>, // Runtime scalar arguments in exact Terminal Psi call order.
        structural_arguments: Vec<StructuralArgument>,
        completion_claim_sources: Vec<CompletionClaimSource>,
        completion_receipts: Vec<CompletionReceipt>,
    },
    PortWrite {
        psi_operation: OperationId,
        service: ServiceId,
        port: u16,
        value: u8,
    },
    RegisterAccess {
        psi_operation: OperationId,
        service: Option<ServiceId>,
        event: terminal_psi::RegisterAccessEvent,
        result: Option<AbstractResult>,
    },
    IntegerConstant {
        psi_operation: OperationId,
        /// Evaluated storage supplying a constant result, including checked index uses.
        observed: Option<StructuralArgument>,
        result: ValueId,
        scalar_type: ScalarType,
        value: IntegerValue,
    },
    /// Fixed-width (`65..=4096`-bit) compile-time integer constant stored as
    /// canonical little-endian two's-complement 64-bit limbs.
    WideIntegerConstant {
        psi_operation: OperationId,
        result: ValueId,
        scalar_type: ScalarType,
        limbs: std::sync::Arc<[u64]>,
    },
    IeeeFloatConstant {
        psi_operation: OperationId,
        result: ValueId,
        value: IeeeFloatValue,
    },
    FloatResultPolicy {
        psi_operation: OperationId,
        result: ValueId,
        format: IeeeFloatFormat,
        policy: terminal_psi::FloatResultPolicy,
    },
    NearestIeeeFloatFusedMultiplyAdd {
        psi_operation: OperationId,
        result: ValueId,
        format: IeeeFloatFormat,
        left: ValueId,
        right: ValueId,
        addend: ValueId,
    },
    IeeeFloatCompare {
        psi_operation: OperationId,
        result: ValueId,
        result_type: semantic_vocabulary::ScalarType,
        comparison: semantic_vocabulary::IeeeFloatComparisonOperation,
        format: IeeeFloatFormat,
        left: ValueId,
        right: ValueId,
    },
    BooleanConstant {
        psi_operation: OperationId,
        result: ValueId,
        result_type: semantic_vocabulary::ScalarType,
        value: bool,
    },
    StructuralScalarFieldRead {
        psi_operation: OperationId,
        result: AbstractResult,
        source: PlaceId,
        path: Vec<semantic_vocabulary::CanonicalStructuralPathSegment>,
        field: semantic_vocabulary::StructuralFieldId,
    },
    BooleanNot {
        psi_operation: OperationId,
        result: ValueId,
        result_type: semantic_vocabulary::ScalarType,
        operand: ValueId,
    },
    BooleanEqual {
        psi_operation: OperationId,
        result: ValueId,
        result_type: semantic_vocabulary::ScalarType,
        left: ValueId,
        right: ValueId,
    },
    IntegerEqual {
        psi_operation: OperationId,
        result: ValueId,
        result_type: semantic_vocabulary::ScalarType,
        left: ValueId,
        right: ValueId,
    },
    IntegerLessThan {
        psi_operation: OperationId,
        result: ValueId,
        result_type: semantic_vocabulary::ScalarType,
        left: ValueId,
        right: ValueId,
    },
    IntegerLessOrEqual {
        psi_operation: OperationId,
        result: ValueId,
        result_type: semantic_vocabulary::ScalarType,
        left: ValueId,
        right: ValueId,
    },
    IntegerBitwiseNot {
        psi_operation: OperationId,
        result: ValueId,
        scalar_type: IntegerType,
        operand: ValueId,
    },
    IntegerBitOp {
        psi_operation: OperationId,
        result: ValueId,
        scalar_type: IntegerType,
        operation: semantic_vocabulary::ScalarBitOperation,
        operand: ValueId,
    },
    IntegerWiden {
        psi_operation: OperationId,
        result: ValueId,
        source_type: IntegerType,
        target_type: IntegerType,
        operand: ValueId,
    },
    IntegerExactCast {
        psi_operation: OperationId,
        obligation: semantic_vocabulary::ObligationId,
        result: ValueId,
        source_type: IntegerType,
        target_type: IntegerType,
        operand: ValueId,
    },
    ScalarRepresentationView {
        psi_operation: OperationId,
        result: ValueId,
        source_type: ScalarType,
        target_type: ScalarType,
        operand: ValueId,
    },
    ScalarSelect {
        psi_operation: OperationId,
        result: AbstractResult,
        condition: ValueId,
        when_true: ValueId,
        when_false: ValueId,
    },
    ScalarClassify {
        psi_operation: OperationId,
        result: AbstractResult,
        value: ValueId,
    },
    ScalarDeclassify {
        psi_operation: OperationId,
        result: AbstractResult,
        value: ValueId,
    },
    IntegerBitwiseAnd {
        psi_operation: OperationId,
        result: ValueId,
        scalar_type: IntegerType,
        left: ValueId,
        right: ValueId,
    },
    IntegerBitwiseOr {
        psi_operation: OperationId,
        result: ValueId,
        scalar_type: IntegerType,
        left: ValueId,
        right: ValueId,
    },
    IntegerBitwiseXor {
        psi_operation: OperationId,
        result: ValueId,
        scalar_type: IntegerType,
        left: ValueId,
        right: ValueId,
    },
    IntegerShift {
        psi_operation: OperationId,
        result: ValueId,
        value_type: IntegerType,
        count_type: IntegerType,
        policy: crate::IntegerShiftPolicy,
        direction: crate::IntegerShiftDirection,
        value: ValueId,
        count: ValueId,
    },
    IntegerArithmetic {
        psi_operation: OperationId,
        result: ValueId,
        scalar_type: IntegerType,
        arithmetic: crate::IntegerArithmetic,
        left: ValueId,
        right: ValueId,
    },
    TrappingInteger {
        psi_operation: OperationId,
        result: ValueId,
        scalar_type: IntegerType, // Result carrier shared by binary arithmetic operands and shifted values.
        operand_type: IntegerType, // Shift count type, conversion source type, or `scalar_type` for binary arithmetic.
        operation: terminal_psi::TrappingIntegerOperation,
    },
    Jump {
        psi_edge: EdgeId,
        target: BlockId,
        bindings: Vec<ValueBinding>,
        structural_bindings: Vec<AbstractStructuralBinding>,
        cleanup_actions: Vec<CleanupAction>, // Exact selected-edge cleanup order; never regroup by kind.
    },
    Conditional {
        condition: ValueId,
        when_true: AbstractSuccessor,
        when_false: AbstractSuccessor,
    },
    StructuralCase {
        /// The checked pre-dispatch read, preserved when a CFG rewrite moves
        /// this terminator into another block. This is not a successor edge.
        psi_block: BlockId,
        source: PlaceId,
        path: Vec<StructuralPathSegment>,
        cases: Vec<AbstractStructuralCaseSuccessor>,
    },
    Return {
        psi_edge: EdgeId,
        result: ValueId,
        value: ValueId,
        scalar_type: ScalarType,
        cleanup_actions: Vec<CleanupAction>, // Executed after the scalar result is materialized.
    },
    ReturnUnit {
        psi_edge: EdgeId,
        cleanup_actions: Vec<CleanupAction>,
    },
    ReturnStructural {
        psi_edge: EdgeId,
        source: PlaceId,
        returned_claims: Vec<StructuralResultClaimBinding>,
        trivial_affine_locals: Vec<(OperationId, PlaceDeclaration, StructuralTypeDeclaration)>,
        cleanup_actions: Vec<CleanupAction>,
    },
    EstablishAccessReference {
        psi_operation: OperationId,
        result: OperationResult,
        source: StructuralArgument,
        correspondence: super::AccessReferenceBacking,
    },
    BorrowAt {
        psi_operation: OperationId,
        result: OperationResult,
        address: ValueId,
        element_count: Option<ValueId>,
    },
    UpgradeMutability {
        psi_operation: OperationId,
        result: OperationResult,
        source: StructuralArgument,
    },
    EstablishReference {
        psi_operation: OperationId,
        result: OperationResult,
        source: StructuralArgument,
        storage: Option<terminal_psi::ReferenceStorageView>,
    },
    ReleaseReference {
        psi_operation: OperationId,
        source: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
    },
    /// No valid execution can reach this terminal: checking established that
    /// the actual observed storage namespace has no admitted value.
    EliminateEmpty {
        psi_edge: EdgeId,
        source: PlaceId,
        path: Vec<StructuralPathSegment>,
    },
    InvokeNoNormal {
        psi_edge: EdgeId,
        callee: MachineId,
        arguments: Vec<ValueId>,
        structural_arguments: Vec<StructuralArgument>,
        claim_transfers: Vec<ClaimTransfer>,
        requirement_obligations: Vec<semantic_vocabulary::ObligationId>,
        crash_continuations: Vec<CrashRouteBucket>,
    },
    ExternalCompletion {
        psi_edge: EdgeId,
        boundary: semantic_vocabulary::BoundaryMachineId,
        kind: semantic_vocabulary::ExternalCompletionKind,
        arguments: Vec<ValueId>,
        structural_arguments: Vec<terminal_psi::StructuralArgument>,
        requirement_obligations: Vec<semantic_vocabulary::ObligationId>,
        frontier_lower_bound: Vec<ClaimId>,
    },
    Crash {
        psi_edge: EdgeId,
        cause: CrashCause,
        site_guard: Vec<terminal_psi::CrashPredicateTerm>,
        frontier_lower_bound: Vec<ClaimId>,
    },
    PrivilegeExit {
        psi_edge: EdgeId,
        machine_control: ServiceId,
        interrupt_control: ServiceId,
        kind: terminal_psi::PrivilegeExitKind,
        operands: Vec<ValueId>,
        restored_registers: Option<StructuralArgument>,
    },
}

// Every structural path an operation reads or writes, in a fixed order. One
// body serves the shared and the mutable accessor so a substitution visits
// exactly the runtime indices that `runtime_indices` reports. An operation's
// own paths come first, then its call arguments, then its edge cleanup paths.
macro_rules! visit_structural_paths {
    ($operation:expr, $visit:ident, $as:ident, $iter:ident, $location:ident, $($mut:tt)?) => {{
        fn cleanup_path(action: &$($mut)? CleanupAction) -> &$($mut)? [StructuralPathSegment] {
            match action {
                CleanupAction::DiscardRoot(_) | CleanupAction::RetireHome(_) => &$($mut)? [],
                CleanupAction::DiscardResidual(discard) => discard.path.$as(),
                CleanupAction::InvokeOwned(cleanup) => cleanup.subject.path.$as(),
            }
        }
        fn byte_operand_path(
            operand: &$($mut)? terminal_psi::control_flow::ByteSequenceOperand,
        ) -> &$($mut)? [StructuralPathSegment] {
            match operand {
                terminal_psi::control_flow::ByteSequenceOperand::Whole { source, .. }
                | terminal_psi::control_flow::ByteSequenceOperand::Field { source, .. } => source.path.$as(),
            }
        }
        match $operation {
            AbstractOperation::AtomicEvent { event, .. } => {
                if let Some(location) = event.$location() {
                    $visit(location.path.$as());
                }
            }
            AbstractOperation::ActivateTaskRegister {
                gdt,
                task_state,
                scratch,
                ..
            } => {
                $visit(gdt.path.$as());
                $visit(task_state.path.$as());
                $visit(scratch.path.$as());
            }
            AbstractOperation::ReloadSegmentDescriptors { gdt, scratch, .. } => {
                $visit(gdt.path.$as());
                $visit(scratch.path.$as());
            }
            AbstractOperation::ReadTaskRegister { .. }
            | AbstractOperation::ReadSegmentSelector { .. } => {},
            AbstractOperation::IntegerConstant { observed: Some(source), .. }
            | AbstractOperation::GlobalDescriptorTable { source, .. }
            | AbstractOperation::FxState { source, .. }
            | AbstractOperation::PrivilegeExit { restored_registers: Some(source), .. }
            | AbstractOperation::PackedIntegerUnary { source, .. }
            | AbstractOperation::PackedFloatUnary { source, .. } => $visit(source.path.$as()),
            AbstractOperation::PackedIntegerBinary { left, right, .. }
            | AbstractOperation::PackedFloatBinary { left, right, .. } => {
                $visit(left.path.$as());
                $visit(right.path.$as());
            }
            AbstractOperation::PackedIntegerTernary {
                a: first_operand,
                b: second_operand,
                c: third_operand,
                ..
            }
            | AbstractOperation::PackedFloatTernary {
                a: first_operand,
                b: second_operand,
                c: third_operand,
                ..
            } => {
                $visit(first_operand.path.$as());
                $visit(second_operand.path.$as());
                $visit(third_operand.path.$as());
            }
            AbstractOperation::EliminateEmpty { path, .. }
            | AbstractOperation::ObserveStorageLocation { path, .. }
            | AbstractOperation::PrimitiveScalarRead { path, .. }
            | AbstractOperation::ReleaseReference { path, .. }
            | AbstractOperation::WriteOnlyPrimitiveStore { path, .. }
            | AbstractOperation::StructuralScalarFieldStore { path, .. }
            | AbstractOperation::StructuralCaseMembership { path, .. }
            | AbstractOperation::StructuralByteSequenceFieldByteStore { path, .. }
            | AbstractOperation::StructuralByteSequenceFieldStore { path, .. }
            | AbstractOperation::StructuralByteViewFieldStore { path, .. }
            | AbstractOperation::StructuralByteSequenceFieldLength { path, .. }
            | AbstractOperation::StructuralByteSequenceFieldRead { path, .. }
            | AbstractOperation::MoveStructuralField { path, .. } => $visit(path.$as()),
            AbstractOperation::ElementViewRead { source, path, .. }
            | AbstractOperation::ElementViewWrite {
                destination: source,
                path,
                ..
            } => {
                $visit(source.path.$as());
                $visit(path.$as());
            }
            AbstractOperation::DecomposeStructuralValue {
                subject: source, ..
            }
            | AbstractOperation::MoveStructuralValue { source, .. }
            | AbstractOperation::ReleaseActivationClaim { source, .. }
            | AbstractOperation::SplitActivationClaim { source, .. } => $visit(source.path.$as()),
            AbstractOperation::MergeActivationClaim { lower, upper, .. } => {
                $visit(lower.path.$as());
                $visit(upper.path.$as());
            }
            AbstractOperation::TransformContent {
                source, parents, ..
            } => std::iter::once(source.path.$as())
                .chain(parents.$iter().map(|parent| parent.path.$as()))
                .for_each(&mut $visit),
            AbstractOperation::StructuralLeafCopy { path, .. } => match path {
                super::StructuralCopyPath::Ordinary(path) => $visit(path.$as()),
                super::StructuralCopyPath::Case(_) => {},
            },
            AbstractOperation::StoreStructuralField { path, value, .. } => {
                $visit(path.$as());
                $visit(value.path.$as());
            }
            AbstractOperation::EstablishRecord { fields, .. }
            | AbstractOperation::EstablishCase { fields, .. } => fields
                .$iter()
                .filter_map(|field| match &$($mut)? field.value {
                    terminal_psi::RecordFieldValue::Structural(argument) => {
                        Some(argument.path.$as())
                    }
                    terminal_psi::RecordFieldValue::Uninitialized | terminal_psi::RecordFieldValue::Scalar { .. } | terminal_psi::RecordFieldValue::PendingScalar { .. } => None,
                })
                .for_each(&mut $visit),
            AbstractOperation::EstablishByteSequenceConcatenation { left, right, .. }
            | AbstractOperation::ByteSequenceEqual { left, right, .. } => {
                $visit(byte_operand_path(left));
                $visit(byte_operand_path(right));
            }
            AbstractOperation::ByteSequencePredicate { operand, .. } => {
                $visit(byte_operand_path(operand))
            }
            AbstractOperation::Jump {
                structural_bindings,
                cleanup_actions,
                ..
            } => structural_bindings
                .$iter()
                .map(|binding| binding.argument.path.$as())
                .chain(cleanup_actions.$iter().map(cleanup_path))
                .for_each(&mut $visit),
            AbstractOperation::Conditional {
                when_true,
                when_false,
                ..
            } => when_true
                .structural_bindings
                .$iter()
                .chain(when_false.structural_bindings.$iter())
                .map(|binding| binding.argument.path.$as())
                .chain(
                    when_true
                        .cleanup_actions
                        .$iter()
                        .chain(when_false.cleanup_actions.$iter())
                        .map(cleanup_path),
                )
                .for_each(&mut $visit),
            AbstractOperation::StructuralCase { path, cases, .. } => {
                $visit(path.$as());
                // All case bindings precede all edge cleanups. Walking cases twice
                // avoids staging the cleanup paths in a separate buffer.
                for case in cases.$iter() {
                    for binding in case.structural_bindings.$iter() {
                        $visit(binding.argument.path.$as());
                    }
                }
                for case in cases.$iter() {
                    case.cleanup_actions.$iter().map(cleanup_path).for_each(&mut $visit);
                }
            }
            AbstractOperation::Return {
                cleanup_actions, ..
            }
            | AbstractOperation::ReturnUnit {
                cleanup_actions, ..
            }
            | AbstractOperation::ReturnStructural {
                cleanup_actions, ..
            } => cleanup_actions.$iter().map(cleanup_path).for_each(&mut $visit),
            AbstractOperation::UpgradeMutability { source, .. }
            | AbstractOperation::EstablishReference { source, .. }
            | AbstractOperation::EstablishAccessReference { source, .. }
            | AbstractOperation::EstablishElementView { source, .. }
            | AbstractOperation::ElementViewLength { source, .. }
            | AbstractOperation::ByteSequenceLength { source, .. }
            | AbstractOperation::ByteSequenceRead { source, .. }
            | AbstractOperation::ByteSequenceWrite { destination: source, .. }
            | AbstractOperation::ByteSequenceSubslice { source, .. }
            | AbstractOperation::ElementViewSubslice { source, .. }
            | AbstractOperation::ElementViewFixedArray { source, .. } => $visit(source.path.$as()),
            AbstractOperation::EstablishStructuralArray {
                elements: structural_arguments,
                ..
            }
            | AbstractOperation::CallStructural {
                structural_arguments,
                ..
            }
            | AbstractOperation::BoundaryCall {
                structural_arguments,
                ..
            }
            | AbstractOperation::ExternalCompletion {
                structural_arguments,
                ..
            }
            | AbstractOperation::InvokeNoNormal {
                structural_arguments,
                ..
            } => structural_arguments
                .$iter()
                .map(|argument| argument.path.$as())
                .for_each(&mut $visit),
            AbstractOperation::EstablishActivationClaim { .. }
            | AbstractOperation::EstablishNativeCodeLayout { .. }
            | AbstractOperation::MachineAddress { .. }
            | AbstractOperation::EstablishScalarArray { .. }
            | AbstractOperation::EstablishPrimitiveLocal { .. }
            | AbstractOperation::PrimitiveLocalStore { .. }
            | AbstractOperation::ByteSequenceStore { .. }
            | AbstractOperation::EstablishByteSequenceLiteral { .. }
            | AbstractOperation::EstablishTrivialAffineLocal { .. }
            | AbstractOperation::EstablishZeroedStructural { .. }
            | AbstractOperation::EstablishStructuralLocal { .. }
            | AbstractOperation::SelectMachine { .. }
            | AbstractOperation::PortWrite { .. }
            | AbstractOperation::RegisterAccess { .. }
            | AbstractOperation::IntegerConstant { .. }
            | AbstractOperation::WideIntegerConstant { .. }
            | AbstractOperation::IeeeFloatConstant { .. }
            | AbstractOperation::FloatResultPolicy { .. }
            | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
            | AbstractOperation::IeeeFloatCompare { .. }
            | AbstractOperation::BooleanConstant { .. }
            | AbstractOperation::StructuralScalarFieldRead { .. }
            | AbstractOperation::BooleanNot { .. }
            | AbstractOperation::BooleanEqual { .. }
            | AbstractOperation::IntegerEqual { .. }
            | AbstractOperation::IntegerLessThan { .. }
            | AbstractOperation::IntegerLessOrEqual { .. }
            | AbstractOperation::IntegerBitwiseNot { .. }
            | AbstractOperation::IntegerBitOp { .. }
            | AbstractOperation::IntegerWiden { .. }
            | AbstractOperation::IntegerExactCast { .. }
            | AbstractOperation::ScalarRepresentationView { .. }
            | AbstractOperation::ScalarSelect { .. }
            | AbstractOperation::ScalarClassify { .. }
            | AbstractOperation::ScalarDeclassify { .. }
            | AbstractOperation::IntegerBitwiseAnd { .. }
            | AbstractOperation::IntegerBitwiseOr { .. }
            | AbstractOperation::IntegerBitwiseXor { .. }
            | AbstractOperation::IntegerShift { .. }
            | AbstractOperation::IntegerArithmetic { .. }
            | AbstractOperation::TrappingInteger { .. }
            | AbstractOperation::BorrowAt { .. }
            | AbstractOperation::Crash { .. }
            | AbstractOperation::PrivilegeExit { .. } => {},
        }
    }};
}

impl AbstractOperation {
    pub fn module_invocation(&self) -> Option<ModuleInvocation<'_>> {
        let (
            site,
            callee,
            arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
        ) = match self {
            Self::CallStructural {
                psi_operation,
                callee: AbstractCallTarget::Machine(callee),
                arguments,
                structural_arguments,
                claim_transfers,
                requirement_obligations,
                crash_continuations,
                ..
            } => (
                (*psi_operation).into(),
                *callee,
                arguments.as_slice(),
                structural_arguments.as_slice(),
                claim_transfers.as_slice(),
                requirement_obligations.as_slice(),
                crash_continuations.as_slice(),
            ),
            Self::InvokeNoNormal {
                psi_edge,
                callee,
                arguments,
                structural_arguments,
                claim_transfers,
                requirement_obligations,
                crash_continuations,
            } => (
                semantic_vocabulary::InvocationSite::InvokeNoNormal(*psi_edge),
                *callee,
                arguments.as_slice(),
                structural_arguments.as_slice(),
                claim_transfers.as_slice(),
                requirement_obligations.as_slice(),
                crash_continuations.as_slice(),
            ),
            Self::EstablishActivationClaim { .. }
            | Self::ReleaseActivationClaim { .. }
            | Self::SplitActivationClaim { .. }
            | Self::MergeActivationClaim { .. }
            | Self::EstablishNativeCodeLayout { .. }
            | Self::MachineAddress { .. }
            | Self::ActivateTaskRegister { .. }
            | Self::ReloadSegmentDescriptors { .. }
            | Self::ReadSegmentSelector { .. }
            | Self::ReadTaskRegister { .. }
            | Self::GlobalDescriptorTable { .. }
            | Self::FxState { .. }
            | Self::ObserveStorageLocation { .. }
            | Self::EstablishScalarArray { .. }
            | Self::EstablishStructuralArray { .. }
            | Self::EstablishPrimitiveLocal { .. }
            | Self::PrimitiveLocalStore { .. }
            | Self::PrimitiveScalarRead { .. }
            | Self::StructuralCaseMembership { .. }
            | Self::ByteSequenceSubslice { .. }
            | Self::ByteSequenceRead { .. }
            | Self::ByteSequencePredicate { .. }
            | Self::ByteSequenceEqual { .. }
            | Self::ByteSequenceWrite { .. }
            | Self::StructuralByteSequenceFieldByteStore { .. }
            | Self::ByteSequenceStore { .. }
            | Self::StructuralByteSequenceFieldStore { .. }
            | Self::StructuralByteViewFieldStore { .. }
            | Self::StructuralByteSequenceFieldRead { .. }
            | Self::StructuralByteSequenceFieldLength { .. }
            | Self::ByteSequenceLength { .. }
            | Self::EstablishElementView { .. }
            | Self::ElementViewLength { .. }
            | Self::ElementViewRead { .. }
            | Self::ElementViewWrite { .. }
            | Self::ElementViewSubslice { .. }
            | Self::ElementViewFixedArray { .. }
            | Self::WriteOnlyPrimitiveStore { .. }
            | Self::StructuralScalarFieldStore { .. }
            | Self::MoveStructuralField { .. }
            | Self::MoveStructuralValue { .. }
            | Self::DecomposeStructuralValue { .. }
            | Self::TransformContent { .. }
            | Self::PackedIntegerUnary { .. }
            | Self::PackedIntegerBinary { .. }
            | Self::PackedFloatUnary { .. }
            | Self::PackedFloatBinary { .. }
            | Self::PackedIntegerTernary { .. }
            | Self::PackedFloatTernary { .. }
            | Self::StructuralLeafCopy { .. }
            | Self::StoreStructuralField { .. }
            | Self::AtomicEvent { .. }
            | Self::EstablishCase { .. }
            | Self::EstablishByteSequenceConcatenation { .. }
            | Self::EstablishByteSequenceLiteral { .. }
            | Self::EstablishTrivialAffineLocal { .. }
            | Self::EstablishZeroedStructural { .. }
            | Self::EstablishStructuralLocal { .. }
            | Self::EstablishRecord { .. }
            | Self::CallStructural { .. }
            | Self::SelectMachine { .. }
            | Self::BoundaryCall { .. }
            | Self::PortWrite { .. }
            | Self::RegisterAccess { .. }
            | Self::IntegerConstant { .. }
            | Self::WideIntegerConstant { .. }
            | Self::IeeeFloatConstant { .. }
            | Self::FloatResultPolicy { .. }
            | Self::NearestIeeeFloatFusedMultiplyAdd { .. }
            | Self::IeeeFloatCompare { .. }
            | Self::BooleanConstant { .. }
            | Self::StructuralScalarFieldRead { .. }
            | Self::BooleanNot { .. }
            | Self::BooleanEqual { .. }
            | Self::IntegerEqual { .. }
            | Self::IntegerLessThan { .. }
            | Self::IntegerLessOrEqual { .. }
            | Self::IntegerBitwiseNot { .. }
            | Self::IntegerBitOp { .. }
            | Self::IntegerWiden { .. }
            | Self::IntegerExactCast { .. }
            | Self::ScalarRepresentationView { .. }
            | Self::ScalarSelect { .. }
            | Self::ScalarClassify { .. }
            | Self::ScalarDeclassify { .. }
            | Self::IntegerBitwiseAnd { .. }
            | Self::IntegerBitwiseOr { .. }
            | Self::IntegerBitwiseXor { .. }
            | Self::IntegerShift { .. }
            | Self::IntegerArithmetic { .. }
            | Self::TrappingInteger { .. }
            | Self::Jump { .. }
            | Self::Conditional { .. }
            | Self::StructuralCase { .. }
            | Self::Return { .. }
            | Self::ReturnUnit { .. }
            | Self::ReturnStructural { .. }
            | Self::EstablishAccessReference { .. }
            | Self::BorrowAt { .. }
            | Self::UpgradeMutability { .. }
            | Self::EstablishReference { .. }
            | Self::ReleaseReference { .. }
            | Self::EliminateEmpty { .. }
            | Self::ExternalCompletion { .. }
            | Self::Crash { .. }
            | Self::PrivilegeExit { .. } => return None,
        };
        Some(ModuleInvocation {
            site,
            callee,
            arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
        })
    }

    pub fn invocation_arguments(&self) -> &[StructuralArgument] {
        match self {
            Self::CallStructural {
                structural_arguments,
                ..
            }
            | Self::BoundaryCall {
                structural_arguments,
                ..
            }
            | Self::ExternalCompletion {
                structural_arguments,
                ..
            }
            | Self::InvokeNoNormal {
                structural_arguments,
                ..
            } => structural_arguments,
            Self::EstablishActivationClaim { .. }
            | Self::ReleaseActivationClaim { .. }
            | Self::SplitActivationClaim { .. }
            | Self::MergeActivationClaim { .. }
            | Self::EstablishNativeCodeLayout { .. }
            | Self::MachineAddress { .. }
            | Self::ActivateTaskRegister { .. }
            | Self::ReloadSegmentDescriptors { .. }
            | Self::ReadSegmentSelector { .. }
            | Self::ReadTaskRegister { .. }
            | Self::GlobalDescriptorTable { .. }
            | Self::FxState { .. }
            | Self::ObserveStorageLocation { .. }
            | Self::EstablishScalarArray { .. }
            | Self::EstablishStructuralArray { .. }
            | Self::EstablishPrimitiveLocal { .. }
            | Self::PrimitiveLocalStore { .. }
            | Self::PrimitiveScalarRead { .. }
            | Self::StructuralCaseMembership { .. }
            | Self::ByteSequenceSubslice { .. }
            | Self::ByteSequenceRead { .. }
            | Self::ByteSequencePredicate { .. }
            | Self::ByteSequenceEqual { .. }
            | Self::ByteSequenceWrite { .. }
            | Self::StructuralByteSequenceFieldByteStore { .. }
            | Self::ByteSequenceStore { .. }
            | Self::StructuralByteSequenceFieldStore { .. }
            | Self::StructuralByteViewFieldStore { .. }
            | Self::StructuralByteSequenceFieldRead { .. }
            | Self::StructuralByteSequenceFieldLength { .. }
            | Self::ByteSequenceLength { .. }
            | Self::EstablishElementView { .. }
            | Self::ElementViewLength { .. }
            | Self::ElementViewRead { .. }
            | Self::ElementViewWrite { .. }
            | Self::ElementViewSubslice { .. }
            | Self::ElementViewFixedArray { .. }
            | Self::WriteOnlyPrimitiveStore { .. }
            | Self::StructuralScalarFieldStore { .. }
            | Self::MoveStructuralField { .. }
            | Self::MoveStructuralValue { .. }
            | Self::DecomposeStructuralValue { .. }
            | Self::TransformContent { .. }
            | Self::PackedIntegerUnary { .. }
            | Self::PackedIntegerBinary { .. }
            | Self::PackedFloatUnary { .. }
            | Self::PackedFloatBinary { .. }
            | Self::PackedIntegerTernary { .. }
            | Self::PackedFloatTernary { .. }
            | Self::StructuralLeafCopy { .. }
            | Self::StoreStructuralField { .. }
            | Self::AtomicEvent { .. }
            | Self::EstablishCase { .. }
            | Self::EstablishByteSequenceConcatenation { .. }
            | Self::EstablishByteSequenceLiteral { .. }
            | Self::EstablishTrivialAffineLocal { .. }
            | Self::EstablishZeroedStructural { .. }
            | Self::EstablishStructuralLocal { .. }
            | Self::EstablishRecord { .. }
            | Self::SelectMachine { .. }
            | Self::PortWrite { .. }
            | Self::RegisterAccess { .. }
            | Self::IntegerConstant { .. }
            | Self::WideIntegerConstant { .. }
            | Self::IeeeFloatConstant { .. }
            | Self::FloatResultPolicy { .. }
            | Self::NearestIeeeFloatFusedMultiplyAdd { .. }
            | Self::IeeeFloatCompare { .. }
            | Self::BooleanConstant { .. }
            | Self::StructuralScalarFieldRead { .. }
            | Self::BooleanNot { .. }
            | Self::BooleanEqual { .. }
            | Self::IntegerEqual { .. }
            | Self::IntegerLessThan { .. }
            | Self::IntegerLessOrEqual { .. }
            | Self::IntegerBitwiseNot { .. }
            | Self::IntegerBitOp { .. }
            | Self::IntegerWiden { .. }
            | Self::IntegerExactCast { .. }
            | Self::ScalarRepresentationView { .. }
            | Self::ScalarSelect { .. }
            | Self::ScalarClassify { .. }
            | Self::ScalarDeclassify { .. }
            | Self::IntegerBitwiseAnd { .. }
            | Self::IntegerBitwiseOr { .. }
            | Self::IntegerBitwiseXor { .. }
            | Self::IntegerShift { .. }
            | Self::IntegerArithmetic { .. }
            | Self::TrappingInteger { .. }
            | Self::Jump { .. }
            | Self::Conditional { .. }
            | Self::StructuralCase { .. }
            | Self::Return { .. }
            | Self::ReturnUnit { .. }
            | Self::ReturnStructural { .. }
            | Self::EstablishAccessReference { .. }
            | Self::BorrowAt { .. }
            | Self::UpgradeMutability { .. }
            | Self::EstablishReference { .. }
            | Self::ReleaseReference { .. }
            | Self::EliminateEmpty { .. }
            | Self::Crash { .. }
            | Self::PrivilegeExit { .. } => &[],
        }
    }

    pub fn cleanup_rosters(&self) -> impl Iterator<Item = (EdgeId, &[CleanupAction])> {
        let (first, second, cases): (_, _, &[crate::AbstractStructuralCaseSuccessor]) = match self {
            Self::Jump {
                psi_edge,
                cleanup_actions,
                ..
            }
            | Self::Return {
                psi_edge,
                cleanup_actions,
                ..
            }
            | Self::ReturnUnit {
                psi_edge,
                cleanup_actions,
            }
            | Self::ReturnStructural {
                psi_edge,
                cleanup_actions,
                ..
            } => (Some((*psi_edge, cleanup_actions.as_slice())), None, &[]),
            Self::Conditional {
                when_true,
                when_false,
                ..
            } => (
                Some((when_true.psi_edge, when_true.cleanup_actions.as_slice())),
                Some((when_false.psi_edge, when_false.cleanup_actions.as_slice())),
                &[],
            ),
            Self::StructuralCase { cases, .. } => (None, None, cases),
            Self::EstablishActivationClaim { .. }
            | Self::ReleaseActivationClaim { .. }
            | Self::SplitActivationClaim { .. }
            | Self::MergeActivationClaim { .. }
            | Self::EstablishNativeCodeLayout { .. }
            | Self::MachineAddress { .. }
            | Self::ActivateTaskRegister { .. }
            | Self::ReloadSegmentDescriptors { .. }
            | Self::ReadSegmentSelector { .. }
            | Self::ReadTaskRegister { .. }
            | Self::GlobalDescriptorTable { .. }
            | Self::FxState { .. }
            | Self::ObserveStorageLocation { .. }
            | Self::EstablishScalarArray { .. }
            | Self::EstablishStructuralArray { .. }
            | Self::EstablishPrimitiveLocal { .. }
            | Self::PrimitiveLocalStore { .. }
            | Self::PrimitiveScalarRead { .. }
            | Self::StructuralCaseMembership { .. }
            | Self::ByteSequenceSubslice { .. }
            | Self::ByteSequenceRead { .. }
            | Self::ByteSequencePredicate { .. }
            | Self::ByteSequenceEqual { .. }
            | Self::ByteSequenceWrite { .. }
            | Self::StructuralByteSequenceFieldByteStore { .. }
            | Self::ByteSequenceStore { .. }
            | Self::StructuralByteSequenceFieldStore { .. }
            | Self::StructuralByteViewFieldStore { .. }
            | Self::StructuralByteSequenceFieldRead { .. }
            | Self::StructuralByteSequenceFieldLength { .. }
            | Self::ByteSequenceLength { .. }
            | Self::EstablishElementView { .. }
            | Self::ElementViewLength { .. }
            | Self::ElementViewRead { .. }
            | Self::ElementViewWrite { .. }
            | Self::ElementViewSubslice { .. }
            | Self::ElementViewFixedArray { .. }
            | Self::WriteOnlyPrimitiveStore { .. }
            | Self::StructuralScalarFieldStore { .. }
            | Self::MoveStructuralField { .. }
            | Self::MoveStructuralValue { .. }
            | Self::DecomposeStructuralValue { .. }
            | Self::TransformContent { .. }
            | Self::PackedIntegerUnary { .. }
            | Self::PackedIntegerBinary { .. }
            | Self::PackedFloatUnary { .. }
            | Self::PackedFloatBinary { .. }
            | Self::PackedIntegerTernary { .. }
            | Self::PackedFloatTernary { .. }
            | Self::StructuralLeafCopy { .. }
            | Self::StoreStructuralField { .. }
            | Self::AtomicEvent { .. }
            | Self::EstablishCase { .. }
            | Self::EstablishByteSequenceConcatenation { .. }
            | Self::EstablishByteSequenceLiteral { .. }
            | Self::EstablishTrivialAffineLocal { .. }
            | Self::EstablishZeroedStructural { .. }
            | Self::EstablishStructuralLocal { .. }
            | Self::EstablishRecord { .. }
            | Self::CallStructural { .. }
            | Self::SelectMachine { .. }
            | Self::BoundaryCall { .. }
            | Self::PortWrite { .. }
            | Self::RegisterAccess { .. }
            | Self::IntegerConstant { .. }
            | Self::WideIntegerConstant { .. }
            | Self::IeeeFloatConstant { .. }
            | Self::FloatResultPolicy { .. }
            | Self::NearestIeeeFloatFusedMultiplyAdd { .. }
            | Self::IeeeFloatCompare { .. }
            | Self::BooleanConstant { .. }
            | Self::StructuralScalarFieldRead { .. }
            | Self::BooleanNot { .. }
            | Self::BooleanEqual { .. }
            | Self::IntegerEqual { .. }
            | Self::IntegerLessThan { .. }
            | Self::IntegerLessOrEqual { .. }
            | Self::IntegerBitwiseNot { .. }
            | Self::IntegerBitOp { .. }
            | Self::IntegerWiden { .. }
            | Self::IntegerExactCast { .. }
            | Self::ScalarRepresentationView { .. }
            | Self::ScalarSelect { .. }
            | Self::ScalarClassify { .. }
            | Self::ScalarDeclassify { .. }
            | Self::IntegerBitwiseAnd { .. }
            | Self::IntegerBitwiseOr { .. }
            | Self::IntegerBitwiseXor { .. }
            | Self::IntegerShift { .. }
            | Self::IntegerArithmetic { .. }
            | Self::TrappingInteger { .. }
            | Self::EstablishAccessReference { .. }
            | Self::BorrowAt { .. }
            | Self::UpgradeMutability { .. }
            | Self::EstablishReference { .. }
            | Self::ReleaseReference { .. }
            | Self::EliminateEmpty { .. }
            | Self::InvokeNoNormal { .. }
            | Self::ExternalCompletion { .. }
            | Self::Crash { .. }
            | Self::PrivilegeExit { .. } => (None, None, &[]),
        };
        first.into_iter().chain(second).chain(
            cases
                .iter()
                .map(|case| (case.psi_edge, case.cleanup_actions.as_slice())),
        )
    }

    pub fn owned_transfer(&self, edge: EdgeId) -> Option<(BlockId, &[AbstractStructuralBinding])> {
        match self {
            Self::Jump {
                psi_edge,
                target,
                structural_bindings,
                ..
            } if *psi_edge == edge => Some((*target, structural_bindings.as_slice())),
            Self::Conditional {
                when_true,
                when_false,
                ..
            } => [when_true, when_false]
                .into_iter()
                .find(|successor| successor.psi_edge == edge)
                .map(|successor| (successor.target, successor.structural_bindings.as_slice())),
            Self::StructuralCase { cases, .. } => cases
                .iter()
                .find(|successor| successor.psi_edge == edge)
                .map(|successor| (successor.target, successor.structural_bindings.as_slice())),
            Self::EstablishActivationClaim { .. }
            | Self::ReleaseActivationClaim { .. }
            | Self::SplitActivationClaim { .. }
            | Self::MergeActivationClaim { .. }
            | Self::EstablishNativeCodeLayout { .. }
            | Self::MachineAddress { .. }
            | Self::ActivateTaskRegister { .. }
            | Self::ReloadSegmentDescriptors { .. }
            | Self::ReadSegmentSelector { .. }
            | Self::ReadTaskRegister { .. }
            | Self::GlobalDescriptorTable { .. }
            | Self::FxState { .. }
            | Self::ObserveStorageLocation { .. }
            | Self::EstablishScalarArray { .. }
            | Self::EstablishStructuralArray { .. }
            | Self::EstablishPrimitiveLocal { .. }
            | Self::PrimitiveLocalStore { .. }
            | Self::PrimitiveScalarRead { .. }
            | Self::StructuralCaseMembership { .. }
            | Self::ByteSequenceSubslice { .. }
            | Self::ByteSequenceRead { .. }
            | Self::ByteSequencePredicate { .. }
            | Self::ByteSequenceEqual { .. }
            | Self::ByteSequenceWrite { .. }
            | Self::StructuralByteSequenceFieldByteStore { .. }
            | Self::ByteSequenceStore { .. }
            | Self::StructuralByteSequenceFieldStore { .. }
            | Self::StructuralByteViewFieldStore { .. }
            | Self::StructuralByteSequenceFieldRead { .. }
            | Self::StructuralByteSequenceFieldLength { .. }
            | Self::ByteSequenceLength { .. }
            | Self::EstablishElementView { .. }
            | Self::ElementViewLength { .. }
            | Self::ElementViewRead { .. }
            | Self::ElementViewWrite { .. }
            | Self::ElementViewSubslice { .. }
            | Self::ElementViewFixedArray { .. }
            | Self::WriteOnlyPrimitiveStore { .. }
            | Self::StructuralScalarFieldStore { .. }
            | Self::MoveStructuralField { .. }
            | Self::MoveStructuralValue { .. }
            | Self::DecomposeStructuralValue { .. }
            | Self::TransformContent { .. }
            | Self::PackedIntegerUnary { .. }
            | Self::PackedIntegerBinary { .. }
            | Self::PackedFloatUnary { .. }
            | Self::PackedFloatBinary { .. }
            | Self::PackedIntegerTernary { .. }
            | Self::PackedFloatTernary { .. }
            | Self::StructuralLeafCopy { .. }
            | Self::StoreStructuralField { .. }
            | Self::AtomicEvent { .. }
            | Self::EstablishCase { .. }
            | Self::EstablishByteSequenceConcatenation { .. }
            | Self::EstablishByteSequenceLiteral { .. }
            | Self::EstablishTrivialAffineLocal { .. }
            | Self::EstablishZeroedStructural { .. }
            | Self::EstablishStructuralLocal { .. }
            | Self::EstablishRecord { .. }
            | Self::CallStructural { .. }
            | Self::SelectMachine { .. }
            | Self::BoundaryCall { .. }
            | Self::PortWrite { .. }
            | Self::RegisterAccess { .. }
            | Self::IntegerConstant { .. }
            | Self::WideIntegerConstant { .. }
            | Self::IeeeFloatConstant { .. }
            | Self::FloatResultPolicy { .. }
            | Self::NearestIeeeFloatFusedMultiplyAdd { .. }
            | Self::IeeeFloatCompare { .. }
            | Self::BooleanConstant { .. }
            | Self::StructuralScalarFieldRead { .. }
            | Self::BooleanNot { .. }
            | Self::BooleanEqual { .. }
            | Self::IntegerEqual { .. }
            | Self::IntegerLessThan { .. }
            | Self::IntegerLessOrEqual { .. }
            | Self::IntegerBitwiseNot { .. }
            | Self::IntegerBitOp { .. }
            | Self::IntegerWiden { .. }
            | Self::IntegerExactCast { .. }
            | Self::ScalarRepresentationView { .. }
            | Self::ScalarSelect { .. }
            | Self::ScalarClassify { .. }
            | Self::ScalarDeclassify { .. }
            | Self::IntegerBitwiseAnd { .. }
            | Self::IntegerBitwiseOr { .. }
            | Self::IntegerBitwiseXor { .. }
            | Self::IntegerShift { .. }
            | Self::IntegerArithmetic { .. }
            | Self::TrappingInteger { .. }
            | Self::Jump { .. }
            | Self::Return { .. }
            | Self::ReturnUnit { .. }
            | Self::ReturnStructural { .. }
            | Self::EstablishAccessReference { .. }
            | Self::BorrowAt { .. }
            | Self::UpgradeMutability { .. }
            | Self::EstablishReference { .. }
            | Self::ReleaseReference { .. }
            | Self::EliminateEmpty { .. }
            | Self::InvokeNoNormal { .. }
            | Self::ExternalCompletion { .. }
            | Self::Crash { .. }
            | Self::PrivilegeExit { .. } => None,
        }
    }

    pub fn materialized_structural_result(&self) -> Option<(OperationId, &OperationResult)> {
        let metadata = self.structural_result_metadata()?;
        match metadata.role {
            StructuralResultRole::OwnedValue | StructuralResultRole::PrimitiveLocalStorage => {
                Some((metadata.operation, metadata.result))
            }
            StructuralResultRole::ViewRecipe => None,
        }
    }

    pub fn structural_storage(&self) -> Option<StructuralStorageDeclaration> {
        if let Self::EstablishByteSequenceLiteral {
            place,
            structural_type,
            ..
        } = self
        {
            return Some(StructuralStorageDeclaration {
                place: place.id,
                structural_type: structural_type.id,
                access: terminal_psi::StructuralAccess::SharedBorrow,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            });
        }
        let (_, result) = self.structural_result()?;
        Some(StructuralStorageDeclaration {
            place: result.place,
            structural_type: result.structural_type,
            access: terminal_psi::StructuralAccess::Owned,
            multiplicity: result.multiplicity,
        })
    }

    pub fn structural_result(&self) -> Option<(OperationId, &OperationResult)> {
        let metadata = self.structural_result_metadata()?;
        Some((metadata.operation, metadata.result))
    }

    pub fn structural_result_metadata(&self) -> Option<StructuralResultMetadata<'_>> {
        let (result, role) = match self {
            Self::EstablishPrimitiveLocal { result, .. } => {
                (result, StructuralResultRole::PrimitiveLocalStorage)
            }
            Self::ByteSequenceSubslice { result, .. }
            | Self::EstablishElementView { result, .. }
            | Self::ElementViewSubslice { result, .. } => {
                (result, StructuralResultRole::ViewRecipe)
            }
            Self::AtomicEvent {
                event:
                    crate::AbstractAtomicEvent::CompareExchangeOnce {
                        outcome: result, ..
                    },
                ..
            }
            | Self::EstablishActivationClaim { result, .. }
            | Self::SplitActivationClaim { result, .. }
            | Self::MergeActivationClaim { result, .. }
            | Self::EstablishScalarArray { result, .. }
            | Self::EstablishStructuralArray { result, .. }
            | Self::MoveStructuralField { result, .. }
            | Self::PackedIntegerUnary { result, .. }
            | Self::PackedIntegerBinary { result, .. }
            | Self::PackedIntegerTernary { result, .. }
            | Self::PackedFloatUnary { result, .. }
            | Self::PackedFloatBinary { result, .. }
            | Self::PackedFloatTernary { result, .. }
            | Self::StructuralLeafCopy { result, .. }
            | Self::MoveStructuralValue { result, .. }
            | Self::TransformContent { result, .. }
            | Self::EstablishCase { result, .. }
            | Self::EstablishByteSequenceConcatenation { result, .. }
            | Self::EstablishZeroedStructural { result, .. }
            | Self::EstablishStructuralLocal { result, .. }
            | Self::EstablishNativeCodeLayout { result, .. }
            | Self::EstablishRecord { result, .. }
            | Self::BorrowAt { result, .. }
            | Self::UpgradeMutability { result, .. }
            | Self::EstablishReference { result, .. }
            | Self::EstablishAccessReference { result, .. }
            | Self::ElementViewFixedArray { result, .. }
            | Self::CallStructural {
                result: AbstractStructuralCallResult::Structural { result, .. },
                ..
            }
            | Self::BoundaryCall {
                result: AbstractBoundaryResult::Structural(result),
                ..
            } => (result, StructuralResultRole::OwnedValue),
            Self::ReleaseActivationClaim { .. }
            | Self::MachineAddress { .. }
            | Self::ActivateTaskRegister { .. }
            | Self::ReloadSegmentDescriptors { .. }
            | Self::ReadSegmentSelector { .. }
            | Self::ReadTaskRegister { .. }
            | Self::GlobalDescriptorTable { .. }
            | Self::FxState { .. }
            | Self::ObserveStorageLocation { .. }
            | Self::PrimitiveLocalStore { .. }
            | Self::PrimitiveScalarRead { .. }
            | Self::StructuralCaseMembership { .. }
            | Self::ByteSequenceRead { .. }
            | Self::ByteSequencePredicate { .. }
            | Self::ByteSequenceEqual { .. }
            | Self::ByteSequenceWrite { .. }
            | Self::StructuralByteSequenceFieldByteStore { .. }
            | Self::ByteSequenceStore { .. }
            | Self::StructuralByteSequenceFieldStore { .. }
            | Self::StructuralByteViewFieldStore { .. }
            | Self::StructuralByteSequenceFieldRead { .. }
            | Self::StructuralByteSequenceFieldLength { .. }
            | Self::ByteSequenceLength { .. }
            | Self::ElementViewLength { .. }
            | Self::ElementViewRead { .. }
            | Self::ElementViewWrite { .. }
            | Self::WriteOnlyPrimitiveStore { .. }
            | Self::StructuralScalarFieldStore { .. }
            | Self::DecomposeStructuralValue { .. }
            | Self::StoreStructuralField { .. }
            | Self::AtomicEvent { .. }
            | Self::EstablishByteSequenceLiteral { .. }
            | Self::EstablishTrivialAffineLocal { .. }
            | Self::CallStructural { .. }
            | Self::SelectMachine { .. }
            | Self::BoundaryCall { .. }
            | Self::PortWrite { .. }
            | Self::RegisterAccess { .. }
            | Self::IntegerConstant { .. }
            | Self::WideIntegerConstant { .. }
            | Self::IeeeFloatConstant { .. }
            | Self::FloatResultPolicy { .. }
            | Self::NearestIeeeFloatFusedMultiplyAdd { .. }
            | Self::IeeeFloatCompare { .. }
            | Self::BooleanConstant { .. }
            | Self::StructuralScalarFieldRead { .. }
            | Self::BooleanNot { .. }
            | Self::BooleanEqual { .. }
            | Self::IntegerEqual { .. }
            | Self::IntegerLessThan { .. }
            | Self::IntegerLessOrEqual { .. }
            | Self::IntegerBitwiseNot { .. }
            | Self::IntegerBitOp { .. }
            | Self::IntegerWiden { .. }
            | Self::IntegerExactCast { .. }
            | Self::ScalarRepresentationView { .. }
            | Self::ScalarSelect { .. }
            | Self::ScalarClassify { .. }
            | Self::ScalarDeclassify { .. }
            | Self::IntegerBitwiseAnd { .. }
            | Self::IntegerBitwiseOr { .. }
            | Self::IntegerBitwiseXor { .. }
            | Self::IntegerShift { .. }
            | Self::IntegerArithmetic { .. }
            | Self::TrappingInteger { .. }
            | Self::Jump { .. }
            | Self::Conditional { .. }
            | Self::StructuralCase { .. }
            | Self::Return { .. }
            | Self::ReturnUnit { .. }
            | Self::ReturnStructural { .. }
            | Self::ReleaseReference { .. }
            | Self::EliminateEmpty { .. }
            | Self::InvokeNoNormal { .. }
            | Self::ExternalCompletion { .. }
            | Self::Crash { .. }
            | Self::PrivilegeExit { .. } => return None,
        };
        Some(StructuralResultMetadata {
            operation: self.psi_operation()?,
            result,
            role,
        })
    }

    /// The storage a terminator reads before choosing any of its edges: the
    /// discriminator of a dispatch or of an empty elimination. Its runtime
    /// indices belong to the terminator, not to an edge or an operation.
    pub fn terminator_read_path(&self) -> Option<&[StructuralPathSegment]> {
        match self {
            Self::StructuralCase { path, .. } | Self::EliminateEmpty { path, .. } => Some(path),
            Self::EstablishActivationClaim { .. }
            | Self::ReleaseActivationClaim { .. }
            | Self::SplitActivationClaim { .. }
            | Self::MergeActivationClaim { .. }
            | Self::EstablishNativeCodeLayout { .. }
            | Self::MachineAddress { .. }
            | Self::ActivateTaskRegister { .. }
            | Self::ReloadSegmentDescriptors { .. }
            | Self::ReadSegmentSelector { .. }
            | Self::ReadTaskRegister { .. }
            | Self::GlobalDescriptorTable { .. }
            | Self::FxState { .. }
            | Self::ObserveStorageLocation { .. }
            | Self::EstablishScalarArray { .. }
            | Self::EstablishStructuralArray { .. }
            | Self::EstablishPrimitiveLocal { .. }
            | Self::PrimitiveLocalStore { .. }
            | Self::PrimitiveScalarRead { .. }
            | Self::StructuralCaseMembership { .. }
            | Self::ByteSequenceSubslice { .. }
            | Self::ByteSequenceRead { .. }
            | Self::ByteSequencePredicate { .. }
            | Self::ByteSequenceEqual { .. }
            | Self::ByteSequenceWrite { .. }
            | Self::StructuralByteSequenceFieldByteStore { .. }
            | Self::ByteSequenceStore { .. }
            | Self::StructuralByteSequenceFieldStore { .. }
            | Self::StructuralByteViewFieldStore { .. }
            | Self::StructuralByteSequenceFieldRead { .. }
            | Self::StructuralByteSequenceFieldLength { .. }
            | Self::ByteSequenceLength { .. }
            | Self::EstablishElementView { .. }
            | Self::ElementViewLength { .. }
            | Self::ElementViewRead { .. }
            | Self::ElementViewWrite { .. }
            | Self::ElementViewSubslice { .. }
            | Self::ElementViewFixedArray { .. }
            | Self::WriteOnlyPrimitiveStore { .. }
            | Self::StructuralScalarFieldStore { .. }
            | Self::MoveStructuralField { .. }
            | Self::MoveStructuralValue { .. }
            | Self::DecomposeStructuralValue { .. }
            | Self::TransformContent { .. }
            | Self::PackedIntegerUnary { .. }
            | Self::PackedIntegerBinary { .. }
            | Self::PackedFloatUnary { .. }
            | Self::PackedFloatBinary { .. }
            | Self::PackedIntegerTernary { .. }
            | Self::PackedFloatTernary { .. }
            | Self::StructuralLeafCopy { .. }
            | Self::StoreStructuralField { .. }
            | Self::AtomicEvent { .. }
            | Self::EstablishCase { .. }
            | Self::EstablishByteSequenceConcatenation { .. }
            | Self::EstablishByteSequenceLiteral { .. }
            | Self::EstablishTrivialAffineLocal { .. }
            | Self::EstablishZeroedStructural { .. }
            | Self::EstablishStructuralLocal { .. }
            | Self::EstablishRecord { .. }
            | Self::CallStructural { .. }
            | Self::SelectMachine { .. }
            | Self::BoundaryCall { .. }
            | Self::PortWrite { .. }
            | Self::RegisterAccess { .. }
            | Self::IntegerConstant { .. }
            | Self::WideIntegerConstant { .. }
            | Self::IeeeFloatConstant { .. }
            | Self::FloatResultPolicy { .. }
            | Self::NearestIeeeFloatFusedMultiplyAdd { .. }
            | Self::IeeeFloatCompare { .. }
            | Self::BooleanConstant { .. }
            | Self::StructuralScalarFieldRead { .. }
            | Self::BooleanNot { .. }
            | Self::BooleanEqual { .. }
            | Self::IntegerEqual { .. }
            | Self::IntegerLessThan { .. }
            | Self::IntegerLessOrEqual { .. }
            | Self::IntegerBitwiseNot { .. }
            | Self::IntegerBitOp { .. }
            | Self::IntegerWiden { .. }
            | Self::IntegerExactCast { .. }
            | Self::ScalarRepresentationView { .. }
            | Self::ScalarSelect { .. }
            | Self::ScalarClassify { .. }
            | Self::ScalarDeclassify { .. }
            | Self::IntegerBitwiseAnd { .. }
            | Self::IntegerBitwiseOr { .. }
            | Self::IntegerBitwiseXor { .. }
            | Self::IntegerShift { .. }
            | Self::IntegerArithmetic { .. }
            | Self::TrappingInteger { .. }
            | Self::Jump { .. }
            | Self::Conditional { .. }
            | Self::Return { .. }
            | Self::ReturnUnit { .. }
            | Self::ReturnStructural { .. }
            | Self::EstablishAccessReference { .. }
            | Self::BorrowAt { .. }
            | Self::UpgradeMutability { .. }
            | Self::EstablishReference { .. }
            | Self::ReleaseReference { .. }
            | Self::InvokeNoNormal { .. }
            | Self::ExternalCompletion { .. }
            | Self::Crash { .. }
            | Self::PrivilegeExit { .. } => None,
        }
    }

    /// Visit paths in operand order, including empty paths and edge cleanups.
    pub fn for_each_structural_path(&self, mut visit: impl FnMut(&[StructuralPathSegment])) {
        visit_structural_paths!(self, visit, as_slice, iter, location,);
    }

    /// Visit the same paths as [`Self::for_each_structural_path`] for substitution.
    pub fn for_each_structural_path_mut(
        &mut self,
        mut visit: impl FnMut(&mut [StructuralPathSegment]),
    ) {
        visit_structural_paths!(self, visit, as_mut_slice, iter_mut, location_mut, mut);
    }

    pub fn for_each_runtime_index(
        &self,
        mut visit: impl FnMut(ValueId, semantic_vocabulary::ObligationId),
    ) {
        self.for_each_structural_path(|path| {
            for (index, obligation) in path.iter().filter_map(StructuralPathSegment::runtime_index)
            {
                visit(index, obligation);
            }
        });
    }

    pub fn runtime_indices(&self) -> Vec<(ValueId, semantic_vocabulary::ObligationId)> {
        let mut indices = Vec::new();
        self.for_each_runtime_index(|index, obligation| indices.push((index, obligation)));
        indices
    }

    /// Visits each runtime index scalar that [`Self::runtime_indices`] reports.
    pub fn for_each_runtime_index_mut(&mut self, mut visit: impl FnMut(&mut ValueId)) {
        self.for_each_structural_path_mut(|path| {
            for segment in path {
                if let StructuralPathSegment::RuntimeIndex { index, .. } = segment {
                    visit(index);
                }
            }
        });
    }

    pub fn psi_operation(&self) -> Option<OperationId> {
        match self {
            Self::EstablishActivationClaim { psi_operation, .. }
            | Self::SplitActivationClaim { psi_operation, .. }
            | Self::MergeActivationClaim { psi_operation, .. }
            | Self::ReleaseActivationClaim { psi_operation, .. }
            | Self::WriteOnlyPrimitiveStore { psi_operation, .. }
            | Self::ByteSequenceWrite { psi_operation, .. }
            | Self::StructuralByteSequenceFieldByteStore { psi_operation, .. }
            | Self::ByteSequenceStore { psi_operation, .. }
            | Self::StructuralByteSequenceFieldStore { psi_operation, .. }
            | Self::StructuralByteViewFieldStore { psi_operation, .. }
            | Self::EstablishPrimitiveLocal { psi_operation, .. }
            | Self::PrimitiveLocalStore { psi_operation, .. }
            | Self::ObserveStorageLocation { psi_operation, .. }
            | Self::GlobalDescriptorTable { psi_operation, .. }
            | Self::FxState { psi_operation, .. }
            | Self::ActivateTaskRegister { psi_operation, .. }
            | Self::ReadTaskRegister { psi_operation, .. }
            | Self::ReloadSegmentDescriptors { psi_operation, .. }
            | Self::ReadSegmentSelector { psi_operation, .. }
            | Self::PrimitiveScalarRead { psi_operation, .. }
            | Self::StructuralCaseMembership { psi_operation, .. }
            | Self::StructuralByteSequenceFieldLength { psi_operation, .. }
            | Self::StructuralByteSequenceFieldRead { psi_operation, .. }
            | Self::StructuralScalarFieldStore { psi_operation, .. }
            | Self::MoveStructuralField { psi_operation, .. }
            | Self::StoreStructuralField { psi_operation, .. }
            | Self::PackedIntegerUnary { psi_operation, .. }
            | Self::PackedIntegerBinary { psi_operation, .. }
            | Self::PackedIntegerTernary { psi_operation, .. }
            | Self::PackedFloatUnary { psi_operation, .. }
            | Self::PackedFloatBinary { psi_operation, .. }
            | Self::PackedFloatTernary { psi_operation, .. }
            | Self::StructuralLeafCopy { psi_operation, .. }
            | Self::MoveStructuralValue { psi_operation, .. }
            | Self::DecomposeStructuralValue { psi_operation, .. }
            | Self::TransformContent { psi_operation, .. }
            | Self::EstablishScalarArray { psi_operation, .. }
            | Self::EstablishStructuralArray { psi_operation, .. }
            | Self::EstablishCase { psi_operation, .. }
            | Self::EstablishByteSequenceLiteral { psi_operation, .. }
            | Self::EstablishByteSequenceConcatenation { psi_operation, .. }
            | Self::EstablishTrivialAffineLocal { psi_operation, .. }
            | Self::EstablishZeroedStructural { psi_operation, .. }
            | Self::EstablishStructuralLocal { psi_operation, .. }
            | Self::EstablishNativeCodeLayout { psi_operation, .. }
            | Self::MachineAddress { psi_operation, .. }
            | Self::EstablishRecord { psi_operation, .. }
            | Self::BorrowAt { psi_operation, .. }
            | Self::UpgradeMutability { psi_operation, .. }
            | Self::EstablishReference { psi_operation, .. }
            | Self::EstablishAccessReference { psi_operation, .. }
            | Self::ReleaseReference { psi_operation, .. }
            | Self::AtomicEvent { psi_operation, .. }
            | Self::CallStructural { psi_operation, .. }
            | Self::SelectMachine { psi_operation, .. }
            | Self::BoundaryCall { psi_operation, .. }
            | Self::PortWrite { psi_operation, .. }
            | Self::RegisterAccess { psi_operation, .. }
            | Self::IntegerConstant { psi_operation, .. }
            | Self::WideIntegerConstant { psi_operation, .. }
            | Self::IeeeFloatConstant { psi_operation, .. }
            | Self::IeeeFloatCompare { psi_operation, .. }
            | Self::FloatResultPolicy { psi_operation, .. }
            | Self::NearestIeeeFloatFusedMultiplyAdd { psi_operation, .. }
            | Self::BooleanConstant { psi_operation, .. }
            | Self::StructuralScalarFieldRead { psi_operation, .. }
            | Self::ByteSequenceRead { psi_operation, .. }
            | Self::ByteSequencePredicate { psi_operation, .. }
            | Self::ByteSequenceEqual { psi_operation, .. }
            | Self::ByteSequenceSubslice { psi_operation, .. }
            | Self::ByteSequenceLength { psi_operation, .. }
            | Self::EstablishElementView { psi_operation, .. }
            | Self::ElementViewLength { psi_operation, .. }
            | Self::ElementViewRead { psi_operation, .. }
            | Self::ElementViewWrite { psi_operation, .. }
            | Self::ElementViewSubslice { psi_operation, .. }
            | Self::ElementViewFixedArray { psi_operation, .. }
            | Self::BooleanNot { psi_operation, .. }
            | Self::BooleanEqual { psi_operation, .. }
            | Self::IntegerEqual { psi_operation, .. }
            | Self::IntegerLessThan { psi_operation, .. }
            | Self::IntegerLessOrEqual { psi_operation, .. }
            | Self::IntegerBitwiseNot { psi_operation, .. }
            | Self::IntegerBitOp { psi_operation, .. }
            | Self::IntegerWiden { psi_operation, .. }
            | Self::IntegerExactCast { psi_operation, .. }
            | Self::ScalarRepresentationView { psi_operation, .. }
            | Self::ScalarSelect { psi_operation, .. }
            | Self::ScalarClassify { psi_operation, .. }
            | Self::ScalarDeclassify { psi_operation, .. }
            | Self::IntegerBitwiseAnd { psi_operation, .. }
            | Self::IntegerBitwiseOr { psi_operation, .. }
            | Self::IntegerBitwiseXor { psi_operation, .. }
            | Self::IntegerShift { psi_operation, .. }
            | Self::IntegerArithmetic { psi_operation, .. }
            | Self::TrappingInteger { psi_operation, .. } => Some(*psi_operation),
            Self::Jump { .. }
            | Self::Conditional { .. }
            | Self::StructuralCase { .. }
            | Self::Return { .. }
            | Self::ReturnUnit { .. }
            | Self::ReturnStructural { .. }
            | Self::ExternalCompletion { .. }
            | Self::InvokeNoNormal { .. }
            | Self::EliminateEmpty { .. }
            | Self::Crash { .. }
            | Self::PrivilegeExit { .. } => None,
        }
    }

    pub fn integer_arithmetic(&self) -> Option<IntegerArithmeticOperands> {
        let Self::IntegerArithmetic {
            psi_operation,
            result,
            scalar_type,
            arithmetic,
            left,
            right,
        } = self
        else {
            return None;
        };
        Some(IntegerArithmeticOperands {
            psi_operation: *psi_operation,
            result: *result,
            scalar_type: *scalar_type,
            arithmetic: *arithmetic,
            left: *left,
            right: *right,
        })
    }

    pub fn integer_shift(&self) -> Option<IntegerShiftOperands> {
        let Self::IntegerShift {
            psi_operation,
            result,
            value_type,
            count_type,
            policy,
            direction,
            value,
            count,
        } = self
        else {
            return None;
        };
        Some(IntegerShiftOperands {
            psi_operation: *psi_operation,
            result: *result,
            value_type: *value_type,
            count_type: *count_type,
            policy: *policy,
            direction: *direction,
            value: *value,
            count: *count,
        })
    }
}

/// Validates that `limbs` is a canonical little-endian two's-complement
/// representation of a `65..=4096`-bit fixed-width integer `scalar_type`
/// (exact limb count `ceil(bits / 64)`, zero-extended top bits for unsigned,
/// sign-extended top bits for signed).
pub fn wide_integer_limbs_valid(scalar_type: IntegerType, limbs: &[u64]) -> bool {
    if scalar_type.carrier() != semantic_vocabulary::IntegerCarrier::Fixed {
        return false;
    }
    let Some(bits) = scalar_type.bits() else {
        return false;
    };
    if bits <= 64 || bits > semantic_vocabulary::MAXIMUM_FIXED_INTEGER_WIDTH {
        return false;
    }
    let expected_limb_count = usize::from(bits.div_ceil(64));
    if limbs.len() != expected_limb_count {
        return false;
    }
    let remainder_bits = bits % 64;
    if remainder_bits == 0 {
        return true;
    }
    let Some(&top_limb) = limbs.last() else {
        return false;
    };
    match scalar_type.sign() {
        semantic_vocabulary::IntegerSign::Unsigned => (top_limb >> remainder_bits) == 0,
        semantic_vocabulary::IntegerSign::Signed => {
            let shift = 64 - remainder_bits;
            (((top_limb as i64) << shift) >> shift) == (top_limb as i64)
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct IntegerShiftOperands {
    pub psi_operation: OperationId,
    pub result: ValueId,
    pub value_type: IntegerType,
    pub count_type: IntegerType,
    pub policy: crate::IntegerShiftPolicy,
    pub direction: crate::IntegerShiftDirection,
    pub value: ValueId,
    pub count: ValueId,
}

#[derive(Debug, Clone, Copy)]
pub struct IntegerArithmeticOperands {
    pub psi_operation: OperationId,
    pub result: ValueId,
    pub scalar_type: IntegerType,
    pub arithmetic: IntegerArithmetic,
    pub left: ValueId,
    pub right: ValueId,
}

#[macro_export]
macro_rules! return_or_return_unit_pattern {
    () => {
        $crate::AbstractOperation::Return { .. } | $crate::AbstractOperation::ReturnUnit { .. }
    };
    ($($fields:tt)+) => {
        $crate::AbstractOperation::Return { $($fields)+ }
            | $crate::AbstractOperation::ReturnUnit { $($fields)+ }
    };
}

#[macro_export]
macro_rules! jump_or_conditional_pattern {
    () => {
        $crate::AbstractOperation::Jump { .. } | $crate::AbstractOperation::Conditional { .. }
    };
}

#[macro_export]
macro_rules! establish_case_or_record_fields_pattern {
    ($fields:ident) => {
        $crate::AbstractOperation::EstablishCase { $fields, .. }
            | $crate::AbstractOperation::EstablishRecord { $fields, .. }
    };
}

#[macro_export]
macro_rules! establish_case_or_record_result_pattern {
    ($result:ident) => {
        $crate::AbstractOperation::EstablishCase { $result, .. }
            | $crate::AbstractOperation::EstablishRecord { $result, .. }
    };
}

#[macro_export]
macro_rules! return_structural_or_crash_pattern {
    () => {
        $crate::AbstractOperation::ReturnStructural { .. }
            | $crate::AbstractOperation::EliminateEmpty { .. }
            | $crate::AbstractOperation::Crash { .. }
    };
}

#[macro_export]
macro_rules! call_structural_or_boundary_call_pattern {
    ($structural_arguments:ident) => {
        $crate::AbstractOperation::InvokeNoNormal {
            $structural_arguments,
            ..
        } | $crate::AbstractOperation::CallStructural {
            $structural_arguments,
            ..
        } | $crate::AbstractOperation::BoundaryCall {
            $structural_arguments,
            ..
        }
    };
}

#[macro_export]
macro_rules! move_or_store_structural_field_pattern {
    () => {
        $crate::AbstractOperation::MoveStructuralField { .. }
            | $crate::AbstractOperation::StoreStructuralField { .. }
    };
}

/// Matches ordinary and case-specific leaf copies. The operation's `path`
/// identifies which kind of copy was selected.
///
/// ```
/// use abstract_operations::{AbstractOperation, structural_leaf_copy_pair_pattern};
///
/// fn is_leaf_copy(operation: &AbstractOperation) -> bool {
///     matches!(operation, structural_leaf_copy_pair_pattern!())
/// }
/// ```
#[macro_export]
macro_rules! structural_leaf_copy_pair_pattern {
    () => {
        $crate::AbstractOperation::StructuralLeafCopy { .. }
    };
}

#[macro_export]
macro_rules! byte_sequence_store_pair_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::ByteSequenceStore { $($fields)* }
            | $crate::AbstractOperation::StructuralByteSequenceFieldStore { $($fields)* }
    };
}

#[macro_export]
macro_rules! byte_sequence_write_pair_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::ByteSequenceWrite { $($fields)* }
            | $crate::AbstractOperation::StructuralByteSequenceFieldByteStore { $($fields)* }
    };
}

#[macro_export]
macro_rules! element_view_or_byte_subslice_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::ElementViewSubslice { $($fields)* }
            | $crate::AbstractOperation::ByteSequenceSubslice { $($fields)* }
    };
}

#[macro_export]
macro_rules! bitwise_or_xor_pair_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::IntegerBitwiseOr { $($fields)* }
            | $crate::AbstractOperation::IntegerBitwiseXor { $($fields)* }
    };
}

#[macro_export]
macro_rules! integer_equal_less_pair_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::IntegerEqual { $($fields)* }
            | $crate::AbstractOperation::IntegerLessThan { $($fields)* }
    };
}

#[macro_export]
macro_rules! byte_len_or_field_read_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::StructuralByteSequenceFieldLength { $($fields)* }
            | $crate::AbstractOperation::StructuralByteSequenceFieldRead { $($fields)* }
    };
}

#[macro_export]
macro_rules! bitwise_not_and_pair_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::IntegerBitwiseNot { $($fields)* }
            | $crate::AbstractOperation::IntegerBitwiseAnd { $($fields)* }
    };
}

#[macro_export]
macro_rules! byte_read_or_field_read_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::ByteSequenceRead { $($fields)* }
            | $crate::AbstractOperation::StructuralByteSequenceFieldRead { $($fields)* }
    };
}

#[macro_export]
macro_rules! element_view_read_write_pair_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::ElementViewRead { $($fields)* }
            | $crate::AbstractOperation::ElementViewWrite { $($fields)* }
    };
}

#[macro_export]
macro_rules! boolean_not_or_equal_pair_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::BooleanNot { $($fields)* }
            | $crate::AbstractOperation::BooleanEqual { $($fields)* }
    };
}

#[macro_export]
macro_rules! primitive_storage_observation_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::ObserveStorageLocation { $($fields)* }
            | $crate::AbstractOperation::PrimitiveScalarRead { $($fields)* }
            | $crate::AbstractOperation::StructuralCaseMembership { $($fields)* }
    };
}

#[macro_export]
macro_rules! integer_widen_or_exact_cast_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::IntegerWiden { $($fields)* }
            | $crate::AbstractOperation::IntegerExactCast { $($fields)* }
    };
}

#[macro_export]
macro_rules! establish_record_or_case_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::EstablishRecord { $($fields)* }
            | $crate::AbstractOperation::EstablishCase { $($fields)* }
    };
}

#[macro_export]
macro_rules! structural_array_or_case_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::EstablishStructuralArray { $($fields)* }
            | $crate::AbstractOperation::EstablishCase { $($fields)* }
    };
}

#[macro_export]
macro_rules! byte_read_predicate_equal_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::ByteSequenceRead { $($fields)* }
            | $crate::AbstractOperation::ByteSequencePredicate { $($fields)* }
            | $crate::AbstractOperation::ByteSequenceEqual { $($fields)* }
    };
}

#[macro_export]
macro_rules! establish_byte_literal_triple_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::EstablishByteSequenceConcatenation { $($fields)* }
            | $crate::AbstractOperation::EstablishByteSequenceLiteral { $($fields)* }
            | $crate::AbstractOperation::EstablishTrivialAffineLocal { $($fields)* }
    };
}

#[macro_export]
macro_rules! primitive_local_triple_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::EstablishPrimitiveLocal { $($fields)* }
            | $crate::AbstractOperation::PrimitiveLocalStore { $($fields)* }
            | $crate::AbstractOperation::WriteOnlyPrimitiveStore { $($fields)* }
    };
}

#[macro_export]
macro_rules! structural_establish_triple_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::EstablishZeroedStructural { $($fields)* }
            | $crate::AbstractOperation::EstablishStructuralLocal { $($fields)* }
            | $crate::AbstractOperation::EstablishRecord { $($fields)* }
    };
}

#[macro_export]
macro_rules! byte_view_triple_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::StructuralByteViewFieldStore { $($fields)* }
            | $crate::AbstractOperation::StructuralByteSequenceFieldByteStore { $($fields)* }
            | $crate::AbstractOperation::ByteSequenceSubslice { $($fields)* }
    };
}

#[macro_export]
macro_rules! bitwise_not_or_less_pair_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::IntegerBitwiseNot { $($fields)* }
            | $crate::AbstractOperation::IntegerLessOrEqual { $($fields)* }
    };
}

#[macro_export]
macro_rules! bitwise_and_or_view_pair_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::IntegerBitwiseAnd { $($fields)* }
            | $crate::AbstractOperation::ScalarRepresentationView { $($fields)* }
    };
}

#[macro_export]
macro_rules! byte_literal_establish_pair_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::EstablishByteSequenceLiteral { $($fields)* }
            | $crate::AbstractOperation::EstablishTrivialAffineLocal { $($fields)* }
    };
}

#[macro_export]
macro_rules! boundary_or_structural_call_pair_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::BoundaryCall { $($fields)* }
            | $crate::AbstractOperation::CallStructural { $($fields)* }
    };
}

#[macro_export]
macro_rules! byte_view_length_triple_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::ByteSequenceLength { $($fields)* }
            | $crate::AbstractOperation::ElementViewLength { $($fields)* }
            | $crate::AbstractOperation::EstablishElementView { $($fields)* }
    };
}

#[macro_export]
macro_rules! byte_read_subslice_triple_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::ByteSequenceLength { $($fields)* }
            | $crate::AbstractOperation::ByteSequenceRead { $($fields)* }
            | $crate::AbstractOperation::ByteSequenceSubslice { $($fields)* }
    };
}

#[macro_export]
macro_rules! integer_dispatch_triple_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::IntegerArithmetic { $($fields)* }
            | $crate::AbstractOperation::IntegerShift { $($fields)* }
            | $crate::AbstractOperation::TrappingInteger { $($fields)* }
    };
}

#[macro_export]
macro_rules! constant_value_triple_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::BooleanConstant { $($fields)* }
            | $crate::AbstractOperation::IeeeFloatConstant { $($fields)* }
            | $crate::AbstractOperation::IntegerConstant { $($fields)* }
    };
}

#[macro_export]
macro_rules! establish_set_quint_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::ByteSequenceSubslice { $($fields)* }
            | $crate::AbstractOperation::EstablishByteSequenceConcatenation { $($fields)* }
            | $crate::AbstractOperation::EstablishPrimitiveLocal { $($fields)* }
            | $crate::AbstractOperation::EstablishScalarArray { $($fields)* }
            | $crate::AbstractOperation::EstablishStructuralArray { $($fields)* }
    };
}

#[macro_export]
macro_rules! scalar_storage_observation_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::ObserveStorageLocation { $($fields)* }
            | $crate::AbstractOperation::PrimitiveScalarRead { $($fields)* }
            | $crate::AbstractOperation::StructuralCaseMembership { $($fields)* }
            | $crate::AbstractOperation::StructuralScalarFieldRead { $($fields)* }
    };
}

#[macro_export]
macro_rules! establish_or_subslice_set_pattern {
    ($($fields:tt)*) => {
        $crate::AbstractOperation::ByteSequenceSubslice { $($fields)* }
            | $crate::AbstractOperation::ElementViewSubslice { $($fields)* }
            | $crate::AbstractOperation::EstablishByteSequenceConcatenation { $($fields)* }
            | $crate::AbstractOperation::EstablishElementView { $($fields)* }
            | $crate::AbstractOperation::EstablishPrimitiveLocal { $($fields)* }
            | $crate::AbstractOperation::EstablishScalarArray { $($fields)* }
            | $crate::AbstractOperation::EstablishStructuralArray { $($fields)* }
    };
}

#[cfg(test)]
mod structural_path_tests;
