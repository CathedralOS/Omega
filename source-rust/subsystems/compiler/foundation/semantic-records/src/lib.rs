//! Leaf definitions shared by source forms, canonical Psi and independent
//! checking: typed coordinates, scalar and proposition records, proof schemas,
//! storage places and boundary contracts. Record codecs bind their exact tags.
//!
//! This owner has no executable program graph, source lookup, target producer,
//! or runtime authority. Generic ID tables and sets belong to arena; hashing and
//! byte encoding belong to wire. Consumers carry established values forward.

#![forbid(unsafe_code)]

mod clause_identity;
mod declaration_contracts;
pub use self::declaration_contracts::{
    BlockingInterface, BlockingPlan, BlockingSummary, ExternalBindingId, ExternalBindingIdentity,
    ExternalBindingMechanism, RANKING_VIEW_CORE_SOURCE, RankingViewDeclaration, RankingViewId,
    SemanticDomainId, ServiceReachId, ServiceReachInterface, ServiceReachPlan, ServiceReachRowId,
    ServiceReachSummary, SuspensionInterface, SuspensionPlan, SuspensionSummary,
    SynchronousInvocationInterface, SynchronousInvocationPlan,
};
pub use clause_identity::{
    ClauseCarrier, ClauseDeclaration, ClauseIdentity, ClauseOperand, ClauseValue,
};
mod declaration_descriptions;
pub use declaration_descriptions::{
    FieldInfoDescription, FunctionFieldBinding, ParameterDescription,
};
pub mod dependency_reach;
pub mod provider_identity;

pub mod identity_encoding;
pub mod structural_path_encoding;

/// Two eight-lane arrays supply the signed lanes for arithmetic or a constant shuffle.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedIntegerBinaryOperation {
    WrappingAddI16x8,
    WrappingSubI16x8,
    ShuffleI16x8 { lanes: [u8; 8] },
    WrappingAddU8x16,
    MinI16x8,
    CmpGtI16x8,
    BitAndI16x8,
    BitAndNotI16x8,
    WrappingAddU32x4,
    UdotU8x16ToU32x4,
    BitXorU64x2,
    ClmulStepU64x2,
    AbsDiffI16x8,
    WrappingMulI16x8,
    ShuffleBytesU8x16,
    BitOrU8x16,
    WrappingAddI32x4,
    WrappingMulI32x4,
    WrappingSubI32x4,
    PackI32x4PairToI16x8Saturating,
    ConcatU8x8,
    NarrowPairI16x8ToU8x16Saturating,
    CmpEqU8x16,
    CmpGtI8x16,
    BitAndU8x16,
    BitAndU32x4,
    BitAndNotU32x4,
    BitXorU32x4,
    BitOrU32x4,
    UnpackLowDoublewordsU32x4,
    UnpackHighDoublewordsU32x4,
    UnpackLowQuadwordsU32x4,
    UnpackHighQuadwordsU32x4,
}

/// One read-only packed array produces a fresh fixed array.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedIntegerUnaryOperation {
    ShiftRightArithmeticI16x8 { count: u8 },
    WidenU8x8ToI16x8,
    NarrowI16x8ToU8x8Saturating,
    LoadI16x4ZeroExtend,
    WidenU8x4ToI16x8,
    NarrowI16x8ToU8x4Saturating,
    AbsI16x8,
    ShiftRightArithmeticI32x4 { count: u8 },
    WidenI16x4ToI32x4,
    NarrowI32x4ToI16x4Saturating,
    Deinterleave3U8x16,
    Interleave3U8x16,
    Deinterleave4U8x16,
    Interleave4U8x16,
    Interleave4U8x8,
    WidenDupU8x4ToI16x8,
    RoundingShiftRightArithmeticI32x4 { count: u8 },
    WidenLowI16x8ToI32x4,
    WidenHighI16x8ToI32x4,
    MovemaskU8x16,
    ShiftLeftU32x4 { count: u8 },
    ShiftRightLogicalU32x4 { count: u8 },
    LoadLeU32x4,
}

/// Binary packed IEEE-754 binary32 operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedFloatBinaryOperation {
    AddF32x4,
    SubF32x4,
    MulF32x4,
    Dot1F32x8,
}

/// Ternary packed IEEE-754 binary32 operations (FMA and offset/strided dot products).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedFloatTernaryOperation {
    FmaF32x4,
    Dot1F32x64,
    Dot4F32x1024x2048,
}

// Call obligations and runtime lowering use the same two declaration
// namespaces. Keeping this existing target identity in the shared vocabulary
// lets check tables name a boundary without depending on the artifact crate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum TargetMachineCallable {
    Machine(MachineId),
    Boundary(BoundaryMachineId),
}

/// A known mismatch between two already-resolved callable signatures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallableShapeMismatch {
    GenericArity { required: usize, actual: usize },
    ParameterArity { required: usize, actual: usize },
    ParameterMode { position: usize },
    ParameterType { position: usize },
    ReturnType,
}

impl From<MachineId> for TargetMachineCallable {
    fn from(machine: MachineId) -> Self {
        Self::Machine(machine)
    }
}

mod source_review;
pub mod source_selections;
pub use source_review::{IntegerBinaryKind, SemanticDependencyKind};

mod float_integer_conversions;
pub use float_integer_conversions::{
    FloatIntegerConversion, FloatIntegerConversionError, fixed_integer_type,
    float_integer_failure_condition, float_integer_preconditions,
};

mod float_meaning_clauses;
pub use float_meaning_clauses::{
    FloatMeaningClauseOperand, FloatMeaningClauseValue, FloatMeaningSlot,
};

pub(crate) use ::wire::codec_bytes;

mod behavior_policy;
mod boundary;
mod scalar_condition_role;
mod scalars;
pub use scalar_condition_role::ScalarConditionRole;
mod storage;
pub use behavior_policy::{CrashCause, TerminalAuthorityClass};
mod terminal_authority;
pub use boundary::callback_identities::{
    BoundaryNativeParameterOrigin, CallbackRequirementId, NativeParameterId, StaticMachineBinderId,
    callback_nominal_report_fingerprint, callback_requirement_id, nominal_callback_binder_id,
    nominal_callback_native_parameter_id,
};
pub use terminal_authority::{PortableFilesystemAuthorityFacet, TerminalAuthorityDisposition};
pub mod byte_predicates;
mod closed_integers;
pub mod compiler_evaluation;
mod identity;
mod proposition;
pub use boundary::program_entry::{
    ProgramEntryArgument, ProgramEntrySchema, ProgramEntrySourceCatalog,
    ProgramEntrySourceContract, ProgramStorageEntryRootRole,
};
pub use closed_integers::{ClosedIntegerType, ClosedScalarType, IntegerWidthClosureError};
pub use storage::atomic_cell::AtomicCellType;
pub use storage::target_carrier_layout::TargetCarrierLayout;

pub use scalars::ieee_float_comparison_operation::IeeeFloatComparisonOperation;
pub use scalars::qualified_scalar_type::QualifiedScalarType;
pub use scalars::scalar_refinement::{ScalarRefinement, ScalarRefinementError};
pub use storage::reference_origins::ReferenceOriginExtent;

pub use byte_predicates::{ByteSequencePredicate, ByteSequencePredicateSet};
mod synchronous_invocation;
pub use identity::{
    AdmissionSiteId, BlockId, BoundaryCompletion, BoundaryMachineId, BoundaryRequirementKind,
    CallableContractId, CallableInvocationSite, CallingAbiIdentity, CallingDeclarationOwner,
    CallingGenericFormal, CallingOperandKind, CallingSignatureId, CallingStaticOperand, ClaimId,
    ContentDomainId, ContractId, CycleComponentId, DomainSemanticId, EdgeId, EvidenceIdentity,
    EvidenceTermId, ExternalCompletionKind, InvocationSite, MachineDescriptorId, MachineId,
    ObligationId, OperationId, PackageKeyIdentity, PlaceId, ProfileDecisionId, PropositionId,
    RankingRelationId, RecursiveComponentId, ScalarApplicationId, ScalarDomainId,
    ScalarQualificationSetId, SelectionDeclarationId, SelectionQuestionId, ServiceId,
    StructuralCaseId, StructuralDomainId, StructuralFieldId, StructuralTypeId,
    SuspensionCrossingId, ValueId, WorkScheduleIdentity,
};
pub use proposition::{
    CanonicalStructuralPathSegment, IeeeFloatComparisonKind, IeeeFloatFormat,
    IeeeFloatStructuralField, IeeeFloatValue, IntegerCarrier, IntegerMathLiteral, IntegerMathTerm,
    IntegerSign, IntegerType, IntegerValue, IntegerWidth, MAXIMUM_FIXED_INTEGER_WIDTH,
    MathematicalArgument, ProofFormalScope, ProofTerm, ProofTermField, Proposition,
    PropositionContext, PropositionError, ScalarReadProjection, ScalarTerm, ScalarType,
    StructuralCaseSubject, WidthParameter,
};
pub use scalars::bounded_integer_type::BoundedIntegerType;
pub use storage::authored_storage::{
    AuthoredBitFragment, AuthoredBitFragments, AuthoredFieldStorage, AuthoredRecordStorage,
};
pub use storage::content::ContentPlaceSegment as StructuralPlaceSegment;
pub use storage::content::{
    ContentAlgebra, ContentAlgebraKind, ContentConservation, ContentPlaceVersion,
    ContentProjectionExpression, ContentProjectionIdentity, ContentProjectionScalar,
    ContentStructuralPlace, ContentTerm, content_conservation_report_fingerprint,
    encode_fingerprint_string,
};
/// A content place orders case names before field names. Import this concrete
/// type and qualify its variants, for example `ContentPlaceSegment::Case`.
pub type ContentPlaceSegment = StructuralPlaceSegment<false>;
pub use storage::structural_places::{AffineConstructionElement, StructuralPlaceKind};
pub use synchronous_invocation::{
    InvocationPathSegment, SynchronousInvocation, display_invocation_path,
};

pub use boundary::foreign_locator::{
    ForeignExportCandidate, ForeignLocatorCandidate, NativeBindingLocator,
};

/// The termination promise a callable publishes. A local body proof is kept
/// separately; absence of a promise never asserts that execution will finish.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Termination {
    Terminates,
    NoGuarantee,
}

/// Whether a callable publishes its complete crash routes. An open static
/// requirement grants no closed runtime crash promise.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallableCrashPolicy {
    Closed,
    Open,
}

/// The exact target's mathematical interpretation of address inputs. This
/// describes proof values; it supplies no native storage or access authority.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScalarAddressModel {
    pub target: String,
    pub carrier: ClosedIntegerType,
    pub semantics_version: u32,
    pub commitment: [u8; 32],
}

impl ScalarAddressModel {
    /// Whether the model fixes an address carrier, a semantics version and a
    /// commitment, so that an address input of the target has a mathematical
    /// meaning a proof can use.
    pub fn is_mathematical(&self) -> bool {
        self.carrier.is_address() && self.semantics_version != 0 && self.commitment != [0; 32]
    }
}
