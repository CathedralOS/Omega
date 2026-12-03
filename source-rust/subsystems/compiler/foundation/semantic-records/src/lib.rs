//! Leaf definitions shared by source forms, canonical Psi and independent
//! checking: typed coordinates, scalar and proposition records, proof schemas,
//! storage places and boundary contracts. Record codecs bind their exact tags.
//!
//! This owner has no executable program graph, source lookup, target producer,
//! or runtime authority. Generic ID tables and sets belong to arena; hashing and
//! byte encoding belong to wire. Consumers carry established values forward.

#![forbid(unsafe_code)]

mod behavior_policy;
mod terminal_authority;
pub use behavior_policy::{CrashCause, TerminalAuthorityClass};
pub use terminal_authority::{PortableFilesystemAuthorityFacet, TerminalAuthorityDisposition};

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
    ProgramEntryArgument, ProgramEntrySchema, ProgramEntrySourceCatalog,
    ProgramEntrySourceContract, ProgramStorageEntryRootRole,
};

pub mod byte_predicates;
pub use byte_predicates::{ByteSequencePredicate, ByteSequencePredicateSet};

mod clause_identity;
#[path = "declaration_contracts/declaration_contracts.rs"]
mod declaration_contracts;
mod declaration_descriptions;
#[path = "declaration_contracts/dependency_reach.rs"]
pub mod dependency_reach;
pub use clause_identity::{
    ClauseCarrier, ClauseDeclaration, ClauseIdentity, ClauseOperand, ClauseValue,
};
pub use declaration_contracts::callable::{
    CallableCrashPolicy, CallableShapeMismatch, TargetMachineCallable, Termination,
};
pub use declaration_contracts::synchronous_invocation::{
    InvocationPathSegment, SynchronousInvocation, display_invocation_path,
};
pub use declaration_contracts::{
    BlockingInterface, BlockingPlan, BlockingSummary, ExternalBindingId, ExternalBindingIdentity,
    ExternalBindingMechanism, RANKING_VIEW_CORE_SOURCE, RankingViewDeclaration, RankingViewId,
    SemanticDomainId, ServiceReachId, ServiceReachInterface, ServiceReachPlan, ServiceReachRowId,
    ServiceReachSummary, SuspensionInterface, SuspensionPlan, SuspensionSummary,
    SynchronousInvocationInterface, SynchronousInvocationPlan,
};
pub use declaration_descriptions::{
    FieldInfoDescription, FunctionFieldBinding, ParameterDescription,
};

pub mod compiler_evaluation;
mod source_review;
pub mod source_selections;
pub use source_review::{IntegerBinaryKind, SemanticDependencyKind};

mod identity;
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

mod proposition;
pub use proposition::float_integer_conversions::{
    FloatIntegerConversion, FloatIntegerConversionError, fixed_integer_type,
    float_integer_failure_condition, float_integer_preconditions,
};
pub use proposition::float_meaning_clauses::{
    FloatMeaningClauseOperand, FloatMeaningClauseValue, FloatMeaningSlot,
};
pub use proposition::{
    CanonicalStructuralPathSegment, IeeeFloatComparisonKind, IeeeFloatFormat,
    IeeeFloatStructuralField, IeeeFloatValue, IntegerCarrier, IntegerMathLiteral, IntegerMathTerm,
    IntegerSign, IntegerType, IntegerValue, IntegerWidth, MAXIMUM_FIXED_INTEGER_WIDTH,
    MathematicalArgument, ProofFormalScope, ProofTerm, ProofTermField, Proposition,
    PropositionContext, PropositionError, ScalarReadProjection, ScalarTerm, ScalarType,
    StructuralCaseSubject, WidthParameter,
};

#[path = "scalars/identity_encoding.rs"]
pub mod identity_encoding;
mod scalars;
pub use scalars::address_model::ScalarAddressModel;
pub use scalars::bounded_integer_type::BoundedIntegerType;
pub use scalars::closed_integers::{ClosedIntegerType, ClosedScalarType, IntegerWidthClosureError};
pub use scalars::ieee_float_comparison_operation::IeeeFloatComparisonOperation;
pub use scalars::packed_operations::{
    PackedFloatBinaryOperation, PackedFloatTernaryOperation, PackedIntegerBinaryOperation,
    PackedIntegerUnaryOperation,
};
pub use scalars::qualified_scalar_type::QualifiedScalarType;
pub use scalars::scalar_condition_role::ScalarConditionRole;
pub use scalars::scalar_refinement::{ScalarRefinement, ScalarRefinementError};

mod storage;
pub mod structural_path_encoding;
pub use storage::atomic_cell::AtomicCellType;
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
pub use storage::reference_origins::ReferenceOriginExtent;
pub use storage::structural_places::{AffineConstructionElement, StructuralPlaceKind};
pub use storage::target_carrier_layout::TargetCarrierLayout;
/// A content place orders case names before field names. Import this concrete
/// type and qualify its variants, for example `ContentPlaceSegment::Case`.
pub type ContentPlaceSegment = StructuralPlaceSegment<false>;

pub(crate) use ::wire::codec_bytes;
