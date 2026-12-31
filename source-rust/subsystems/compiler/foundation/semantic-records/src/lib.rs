// We define the leaf semantic vocabulary shared by source forms, canonical Psi,
// and independent verification: typed coordinates, authority policies and
// dispositions, boundary contracts, declaration contracts, scalar and
// proposition records, storage places, and opt-in stage-boundary fact-transport
// ledgers. Record codecs bind their exact tags here so downstream crates share
// one wire and in-memory representation.

// This crate intentionally has no executable program graph, source lookup,
// target code producer, or runtime authority. Generic dense ID tables and sets
// belong to `arena`; hashing and raw byte encoding belong to `wire`. Consumers
// carry established values forward instead of re-deriving them here.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "authority/behavior_policy/behavior_policy.rs"]
mod behavior_policy;
#[path = "authority/terminal_authority/terminal_authority.rs"]
mod terminal_authority;
pub use behavior_policy::{CrashCause, TerminalAuthorityClass};
pub use terminal_authority::{PortableFilesystemAuthorityFacet, TerminalAuthorityDisposition};

#[path = "boundary/boundary.rs"]
mod boundary;
pub use boundary::callback_identities::{
    BoundaryNativeParameterOrigin, CallbackRequirementId, NativeParameterId, StaticMachineBinderId,
    callback_nominal_report_fingerprint, callback_requirement_id, nominal_callback_binder_id,
    nominal_callback_native_parameter_id,
};
pub use boundary::foreign_locator::{
    ForeignExportCandidate, ForeignLocatorCandidate, NativeBindingLocator,
};
pub use boundary::program_entry::{
    ProgramEntryArgument, ProgramEntrySchema, ProgramEntrySlotName, ProgramEntrySourceCatalog,
    ProgramEntrySourceContract, ProgramStorageEntryRootRole,
};

#[path = "proposition/byte_predicates/byte_predicates.rs"]
pub mod byte_predicates;
pub use byte_predicates::{ByteSequencePredicate, ByteSequencePredicateSet};

#[path = "proposition/clause_identity.rs"]
mod clause_identity;
#[path = "declaration_contracts/declaration_contracts.rs"]
mod declaration_contracts;
#[path = "source/declaration_descriptions.rs"]
mod declaration_descriptions;
#[path = "declaration_contracts/dependency_reach.rs"]
pub mod dependency_reach;
pub use language_core::{RequirementName, SourceLocator};
#[path = "declaration_contracts/synchronous_invocation.rs"]
mod synchronous_invocation;
pub use clause_identity::{
    ByteContentsClauseValue, ClauseCarrier, ClauseDeclaration, ClauseIdentity, ClauseOperand,
    ClauseValue, ProjectedClauseInput,
};
pub use declaration_contracts::callable::{
    CallableCrashPolicy, CallableShapeMismatch, TargetMachineCallable, Termination,
};
pub use declaration_contracts::{
    ExternalBindingId, ExternalBindingIdentity, ExternalBindingMechanism, RANKING_VIEW_CORE_SOURCE,
    RankingViewDeclaration, RankingViewId, SemanticDomainId, ServiceReachId, ServiceReachRowId,
};
pub use declaration_descriptions::{
    CaseInfoDescription, FieldInfoDescription, FunctionFieldBinding, ParameterDescription,
};
pub use synchronous_invocation::{
    InvocationPathSegment, SynchronousInvocation, display_invocation_path,
};

#[path = "source/compiler_evaluation.rs"]
pub mod compiler_evaluation;
#[path = "source/source_review.rs"]
mod source_review;
#[path = "source/source_selections/source_selections.rs"]
pub mod source_selections;
pub use source_review::{IntegerBinaryKind, SemanticDependencyKind};

#[path = "identity/identity.rs"]
mod identity;
#[path = "identity/provider_identity.rs"]
pub mod provider_identity;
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

#[path = "proposition/float_integer_conversions/float_integer_conversions.rs"]
mod float_integer_conversions;
#[path = "proposition/float_meaning_clauses/float_meaning_clauses.rs"]
mod float_meaning_clauses;
#[path = "proposition/proposition.rs"]
mod proposition;
pub use float_integer_conversions::{
    FloatIntegerConversion, FloatIntegerConversionError, fixed_integer_type,
    float_integer_failure_condition, float_integer_preconditions,
};
pub use float_meaning_clauses::{
    FloatMeaningClauseOperand, FloatMeaningClauseValue, FloatMeaningSlot,
};
pub use proposition::{
    BooleanWidth, CanonicalStructuralPathSegment, IeeeFloatComparisonKind, IeeeFloatFormat,
    IeeeFloatStructuralField, IeeeFloatValue, IntegerCarrier, IntegerMathLiteral, IntegerMathTerm,
    IntegerSign, IntegerType, IntegerValue, IntegerWidth, MAXIMUM_FIXED_INTEGER_WIDTH,
    MathematicalArgument, ProofFormalScope, ProofTerm, ProofTermField, Proposition,
    PropositionContext, PropositionError, ScalarReadProjection, ScalarTerm, ScalarType,
    StructuralCaseSubject, WidthParameter,
};

#[path = "scalars/closed_integers/closed_integers.rs"]
mod closed_integers;
#[path = "scalars/identity_encoding.rs"]
pub mod identity_encoding;
#[path = "scalars/scalar_condition_role.rs"]
mod scalar_condition_role;
#[path = "scalars/scalars.rs"]
mod scalars;
pub use closed_integers::{ClosedIntegerType, ClosedScalarType, IntegerWidthClosureError};
pub use scalar_condition_role::ScalarConditionRole;
pub use scalars::address_model::ScalarAddressModel;
pub use scalars::bounded_integer_type::BoundedIntegerType;
pub use scalars::ieee_float_comparison_operation::IeeeFloatComparisonOperation;
pub use scalars::packed_operations::{
    PackedFloatBinaryOperation, PackedFloatTernaryOperation, PackedFloatUnaryOperation,
    PackedIntegerBinaryOperation, PackedIntegerTernaryOperation, PackedIntegerUnaryOperation,
    ScalarBitOperation,
};
pub use scalars::qualified_scalar_type::{QualifiedScalarType, ScalarSecrecy};
pub use scalars::scalar_refinement::{ScalarRefinement, ScalarRefinementError};

#[path = "storage/storage.rs"]
mod storage;
#[path = "proposition/structural_path_encoding.rs"]
pub mod structural_path_encoding;
pub use storage::atomic_cell::AtomicCellType;
pub use storage::authored_storage::{
    AuthoredBitFragment, AuthoredBitFragments, AuthoredFieldStorage, AuthoredRecordStorage,
};
pub use storage::content::ContentPlaceSegment as StructuralPlaceSegment;
pub use storage::content::{
    ContentAlgebra, ContentAlgebraKind, ContentConservation, ContentPlaceVersion,
    ContentProjectionExpression, ContentProjectionIdentity, ContentProjectionScalar,
    ContentStructuralPlace, ContentTerm,
};
pub use storage::reference_origins::ReferenceOriginExtent;
pub use storage::structural_places::{AffineConstructionElement, StructuralPlaceKind};
pub use storage::target_carrier_layout::TargetCarrierLayout;
/// A content place orders case names before field names. Import this concrete
/// type and qualify its variants, for example `ContentPlaceSegment::Case`.
pub type ContentPlaceSegment = StructuralPlaceSegment<false>;

pub mod fact_transport;
pub use fact_transport::{
    AccountingDenominators, AccountingTelemetry, BoundaryDisposition, CompilerImplementation,
    DischargeReason, FACT_ACCOUNTING_REPORT_VERSION, FactBoundaryAccountingReport,
    FactBoundaryLedger, FactConsumerUse, FactFamily, FactOriginStage, FactReportParseError,
    FactSubjectIdentity, FactTransformStep, FactTransportValidationError, FactValidityScope,
    InvalidationReason, MultiSubjectSet, SliceSpan, StageBoundary, SupportingEvidenceKind,
    TrackedSemanticFact, TranslationBasis, UNASSIGNED_CARRIER_ID, UNASSIGNED_SITE_ID,
    summarize_boundary_ledger, validate_boundary_ledger,
};

pub(crate) use ::wire::codec_bytes;

/// Release thread-local iterative drop stacks retained on this thread.
pub fn purge_thread_local_scratch() {
    proposition::purge_thread_local_scratch();
}
