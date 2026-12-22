// Stable, inert review evidence vocabulary and canonical policy-row model emitted
// by compiler-owned projection.
//
// We define the data-oriented value shapes (`PackagePolicyBaseline`,
// `PackagePolicyRow`, and the callable, domain, contract, provider, representation,
// signature, and restricted-build records) together with their offline structural
// invariant validators. Every nominal reference carries an explicit owner so
// unresolved symbols fail closed at validation time, and every collection that
// participates in canonical hashing or diffing is checked for canonical ordering.
//
// Scope boundary: this module only holds inert values and checks their internal
// structural invariants. It never inspects live compiler state, encodes or decodes
// persistence wire bytes (that belongs to `crate::encoding`), or grants package
// admission or execution rights — bindings and schemas recorded here are proposals
// until a root build explicitly admits them.

mod accessors;
mod authority;
#[path = "baseline/baseline.rs"]
mod baseline;
use crate::record::accessors::field_projection_accessors;
pub(crate) use authority::{
    PackageReviewBooleanExpression, PackageReviewDangerousAuthority,
    PackageReviewDangerousAuthoritySlack, PackageReviewIeeeFloatComparisonKind,
    PackageReviewIntegerBinaryKind, PackageReviewIntegerComparisonKind, PackageReviewPrimitiveType,
    PackageReviewProgressSubject, PackageReviewRuntimeIndex, PackageReviewScalarExpression,
    PackageReviewStructuralParameterField, PackageReviewStructuralPredicatePathSegment,
};
pub use authority::{
    PackageReviewCrashCause, PackageReviewCrashInterface, PackageReviewDangerousAuthorityClass,
    PackageReviewInstallationReach, PackageReviewWriteFrameCompleteness,
};
#[cfg(any(test, feature = "full-policy-recovery"))]
pub(crate) use authority::{
    PackageReviewIntegerLiteral, PackageReviewIntegerLiteralLanding, PackageReviewIntegerRange,
};
pub use baseline::{
    PackagePolicyBaseline, PackagePolicyComponentAssumption, PackagePolicyNativeApplication,
    PackagePolicyNativeBinding,
};
use build_providers::acceptance::AcceptedSemanticBinding;
use build_providers::plans::ServiceSchema;
#[cfg(any(test, feature = "full-policy-recovery"))]
pub(crate) use calling::PackagePolicyCallbackInlineField;
pub use calling::{
    PackagePolicyCallbackBinder, PackagePolicyCallbackDemand, PackagePolicyCallbackDestination,
    PackagePolicyCallbackMaterialization, PackagePolicyCallbacks, PackagePolicyCallingOpaqueUse,
    PackagePolicyCallingParameter, PackagePolicyCallingPlan, PackagePolicyEntryControl,
    PackagePolicyMachineRegime, PackagePolicyMachineState, PackagePolicyMachineStateSet,
    PackagePolicyNativeParameter, PackagePolicyNativeParameterOrigin,
    PackagePolicyPhysicalCallingContract, PackagePolicyStatePlan,
};
pub(crate) use calling::{
    PackagePolicyCallbackLayout, PackagePolicyCallbackLayoutApplication, PackagePolicyEntryStack,
    PackagePolicyPreemption,
};
pub use conformances::{
    PackagePolicyClosedConformanceApplication, PackagePolicyConformanceConstArgument,
    PackagePolicyConformanceRow,
};
pub use contracts::{
    PackageReviewArithmeticDomain, PackageReviewByteSequencePredicate,
    PackageReviewCallableContract, PackageReviewCallableSupply, PackageReviewCastForm,
    PackageReviewConstMeaning, PackageReviewConstShape, PackageReviewConstructorField,
    PackageReviewContractBinaryOperator, PackageReviewContractCallTarget,
    PackageReviewContractExpression, PackageReviewContractFact, PackageReviewContractKind,
    PackageReviewContractOperatorMeaning, PackageReviewContractStaticArgument,
    PackageReviewContractUnaryOperator, PackageReviewEvidenceInterface,
    PackageReviewEvidenceRequirement, PackageReviewFloatLiteral, PackageReviewLayoutQueryKind,
    PackageReviewMatchArm, PackageReviewMatchField, PackageReviewMatchFieldAction,
    PackageReviewMatchPattern, PackageReviewOperatorCoordinate, PackageReviewReferenceAccess,
    PackageReviewResultCaseIdentity, PackageReviewSynchronousInvocation,
};
pub(crate) use contracts::{
    PackageReviewAtomicLoadOrdering, PackageReviewContractEvidenceArgument,
    PackageReviewOperatorRealization, PackageReviewPropositionApplication,
    PackageReviewPropositionBinder, PackageReviewPropositionBinderArgumentKind,
    PackageReviewPropositionBinderKind, PackageReviewPropositionBinderValue,
    PackageReviewPropositionParameterApplication, PackageReviewPropositionShape,
    PackageReviewPublicPropositionBody,
};
#[cfg(any(test, feature = "full-policy-recovery"))]
pub(crate) use contracts::{
    PackageReviewContractEvidenceTerm, PackageReviewPropositionBinderArgument,
};
pub(crate) use package::{
    PackagePolicyBoundaryApplicationDemand, PackagePolicyProviderFamily,
    PackagePolicyServiceProgressRoute, PackageReviewBoundaryApplicationArgument,
    PackageReviewProviderFamilyCoverage, PackageReviewProviderSelectionAuthority,
    PackageReviewSymbolicBoundaryApplicationArgument,
};
pub use package::{
    PackagePolicyBoundaryApplicationRealization, PackagePolicyBoundaryApplications,
    PackagePolicyBoundaryGrant, PackagePolicyBoundaryGrantKind, PackagePolicyBoundaryRealization,
    PackagePolicyCallable, PackagePolicyCallableConformance, PackagePolicyCallableRole,
    PackagePolicyCallables, PackagePolicyProviderBinding, PackagePolicyProviderEvaluatedSyscall,
    PackagePolicyProviderExport, PackagePolicyProviderPlan, PackagePolicyProviderRow,
    PackagePolicyReachMember, PackagePolicySelectedProviders, PackagePolicyServiceAuthority,
    PackagePolicyServiceMethod, PackagePolicyServiceReachDependency, PackagePolicyServiceSignature,
    PackagePolicyTerminalPermission, PackagePolicyTerminalPermissions,
    PackagePolicyTerminalService, PackageReviewBoundaryApplication,
    PackageReviewCheckedServiceReach, PackageReviewCompilerIntrinsicExecution,
    PackageReviewProviderGrantSelectorKind, PackageReviewSelectedInstallationReach,
};
#[cfg(any(test, feature = "full-policy-recovery"))]
pub(crate) use package::{
    PackagePolicyProviderFamilyCoordinate, PackagePolicyServiceProgressPremise,
};
pub use policy_rows::{
    PACKAGE_POLICY_ROW_VERSION, PackagePolicyRow, PackagePolicyRowKind, PackagePolicyRowLimits,
    PackagePolicyRowUsage,
};
pub use public_policy::PackagePolicyMachineParameterSignature;
pub(crate) use public_policy::PackagePolicyOperatorShape;
pub(in crate::record) use public_policy::validation;
pub use public_policy::{
    PackagePolicyConformanceShape, PackagePolicyDataShape, PackagePolicyDomainShape,
    PackagePolicyMachineParameterContract, PackagePolicyMathematicalDefinition,
    PackagePolicyPublicApi, PackagePolicyTraitRequirement, PackagePolicyTraitShape,
    PackagePolicyTypeAlias, PackagePolicyTypeParameter, PackagePolicyTypeParameterKind,
};
pub use representation::{
    PackagePolicyRepresentation, PackagePolicyRepresentationAvailability,
    PackagePolicyRepresentationDemand, PackagePolicyRepresentationSelection,
    PackageReviewBoundaryShape, PackageReviewBoundaryShapeField, PackageReviewBoundaryShapeGraph,
    PackageReviewBoundaryValueClass, PackageReviewBoundaryValueLocation,
    PackageReviewBoundaryValuePlacement, PackageReviewBoundaryValueShape,
    PackageReviewIndirectPointerLocation, PackageReviewOpaqueRepresentationApplicationOrigin,
    PackageReviewOpaqueRepresentationCopyDisposition,
    PackageReviewOpaqueRepresentationLifecycleDisposition,
    PackageReviewOpaqueRepresentationMovementRole, PackageReviewOpaqueRepresentationOccurrence,
    PackageReviewOpaqueRepresentationPathElement, PackageReviewRepresentationArchitecture,
    PackageReviewRepresentationObjectFormat, PackageReviewRepresentationTarget,
    PackageReviewRepresentationTargetProfile, PackageReviewSystemVEightbyteClass,
};
pub(crate) use representation::{
    PackageReviewBoundaryCallingPolicy, PackageReviewBoundaryShapeClass,
    PackageReviewMachineRegister,
};
#[cfg(any(test, feature = "full-policy-recovery"))]
pub(crate) use restricted_build::PackagePolicyRequiredOutputs;
pub use restricted_build::PackagePolicyRestrictedBuildRequest;
pub(crate) use restricted_build::{
    PackagePolicyEvaluationSponsorLimits, PackagePolicyFilesystemSponsorLimits,
    PackagePolicyRestrictedBuildBounds, PackagePolicyRestrictedBuildGrant,
    PackagePolicyRestrictedBuildGrantRoot, PackagePolicyRestrictedBuildOperation,
};
use semantic_vocabulary::PackageKeyIdentity;
#[cfg(any(test, feature = "full-policy-recovery"))]
pub(crate) use signatures::PackageReviewPropositionParameterValue;
pub use signatures::{
    PackagePolicyEvaluatedBindingProducer, PackageReviewBorrowOrigin,
    PackageReviewConformanceBound, PackageReviewForeignLocator,
    PackageReviewNativeCallbackParameter, PackageReviewParameterQualification,
    PackageReviewRequirementRealization, PackageReviewReturnedBorrowOrigin,
    PackageReviewSignatureParameter, PackageReviewTraitCompositionKind, PackageReviewTraitParent,
    PackageReviewTypeIdentity,
};
pub(crate) use signatures::{
    PackagePolicyExternalBinding, PackagePolicyExternalCallableSignature,
    PackagePolicyExternalExecutableSupply, PackagePolicyExternalRequirement,
    PackageReviewExternalCallableParameter, PackageReviewPropositionParameterSignature,
};
use source_provenance::PackageSourceConsumptionCommitment;
mod authority_expressions;
#[path = "calling/calling.rs"]
mod calling;
#[path = "conformances/conformances.rs"]
mod conformances;
#[path = "contracts/contracts.rs"]
mod contracts;
#[path = "package/package.rs"]
pub(crate) mod package;
#[path = "policy_rows/policy_rows.rs"]
mod policy_rows;
#[path = "public_policy/public_policy.rs"]
mod public_policy;
mod representation;
mod restricted_build;
#[path = "signatures/signatures.rs"]
pub(crate) mod signatures;

// Callable behavior summaries without source locations or proof receipts.
//
// `PackagePolicyInferredCrash::Unknown` means local dependency analysis had no
// closed summary; `Complete` lists every possible crash cause conservatively.

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyCapabilityFlow {
    pub(crate) capability: PackageReviewNominalIdentity,
    pub(crate) kind: terminal_psi::effect_contracts::CapabilityFlowKind,
}

impl PackagePolicyCapabilityFlow {
    field_projection_accessors!(borrowed capability: &PackageReviewNominalIdentity);
    field_projection_accessors!(copied kind: terminal_psi::effect_contracts::CapabilityFlowKind);
    pub(crate) fn compare_canonical(&self, other: &Self) -> std::cmp::Ordering {
        self.capability
            .cmp(&other.capability)
            .then_with(|| self.kind_tag().cmp(&other.kind_tag()))
    }
    fn kind_tag(&self) -> u8 {
        match self.kind {
            terminal_psi::effect_contracts::CapabilityFlowKind::Uses => 0,
            terminal_psi::effect_contracts::CapabilityFlowKind::Returns => 1,
            terminal_psi::effect_contracts::CapabilityFlowKind::Acquires => 2,
            terminal_psi::effect_contracts::CapabilityFlowKind::Stores => 3,
            terminal_psi::effect_contracts::CapabilityFlowKind::Derives => 4,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyMutation {
    pub completeness: PackageReviewWriteFrameCompleteness,
    pub paths: Vec<String>,
}
impl PackagePolicyMutation {
    field_projection_accessors!(copied completeness: PackageReviewWriteFrameCompleteness);
    field_projection_accessors!(sliced paths: &[String]);
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicyCrashGuard {
    Truth,
    Expression(PackageReviewContractExpression),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyCrashRoute {
    pub cause: PackageReviewCrashCause,
    pub alternative_guards: Vec<PackagePolicyCrashGuard>, // Non-empty and sorted; `Truth` may appear only as the sole entry.
}
impl PackagePolicyCrashRoute {
    field_projection_accessors!(copied cause: PackageReviewCrashCause);
    field_projection_accessors!(sliced alternative_guards: &[PackagePolicyCrashGuard]);
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackagePolicyInferredCrash {
    Unknown,
    Complete {
        causes: Vec<PackageReviewCrashCause>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyCrash {
    pub interface: PackageReviewCrashInterface,
    pub published: Vec<PackagePolicyCrashRoute>,
    pub structural_runtime_requirements: Option<Vec<PackageReviewBooleanExpression>>,
    pub inferred: PackagePolicyInferredCrash,
}
impl PackagePolicyCrash {
    field_projection_accessors!(copied interface: PackageReviewCrashInterface);
    field_projection_accessors!(sliced published: &[PackagePolicyCrashRoute]);
    pub fn structural_runtime_requirements(&self) -> Option<&[PackageReviewBooleanExpression]> {
        self.structural_runtime_requirements.as_deref()
    }
    field_projection_accessors!(borrowed inferred: &PackagePolicyInferredCrash);
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyProgressPremise {
    pub(crate) profile: PackageReviewNominalIdentity,
    pub(crate) subject: PackageReviewProgressSubject,
    pub(crate) projections: Vec<PackageReviewNominalIdentity>,
    pub(crate) establishment_routes: Vec<PackagePolicyServiceProgressRoute>,
}
impl PackagePolicyProgressPremise {}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicyTermination {
    NoGuarantee,
    Terminates {
        premises: Vec<PackagePolicyProgressPremise>,
    },
}

// Public data-type records.
//
// `PackageReviewDataKind::Quotient` stores the underlying type and equivalence
// relation without the formation proof. Properties store declaration multiplicity.

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageReviewDataField {
    pub identity: Option<u64>,
    pub name: String,
    pub relevance: language_core::BindingRelevance,
    pub type_identity: PackageReviewTypeIdentity,
}

impl PackageReviewDataField {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackageReviewDataMember {
    Field(PackageReviewDataField),
    Variant {
        identity: Option<u64>,
        name: String,
        payload: Vec<PackageReviewDataField>,
        retired_payload_identities: Vec<u64>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackageReviewDataKind {
    Ordinary,
    Quotient {
        carrier: PackageReviewTypeIdentity,
        relation: PackageReviewNominalIdentity,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewDataProperties {
    pub multiplicity: language_core::Multiplicity,
}

impl PackageReviewDataProperties {}

// Public domain records.
//
// `PackageReviewDomainSemanticRole` exposes fixed compiler roles without
// leaking internal domain IDs. `PackageReviewDomainEstablishmentRoute` records
// issuer identities without granting call or admission rights.

/// Extra domains required alongside a declaration's predicates and issuers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackageReviewDomainRequirements {
    Inherited(Vec<PackageReviewDomainAtom>),
    Alias(Vec<PackageReviewDomainAtom>),
}

/// A value must satisfy every domain atom; each atom accepts any listed issuer.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewDomainAtom {
    pub declaration: PackageReviewNominalIdentity,
    /// Checked base type and index arguments in declaration order.
    pub arguments: Vec<PackageReviewTypeIdentity>,
    /// `None` allows any issuer; an empty list allows none.
    pub issuance: Option<Vec<PackageReviewDomainEstablishmentRoute>>,
    /// Evaluated access rules from this atom's `access Policy` clause.
    pub access_plan: Option<PackageReviewDomainAccessPlan>,
}

/// Where a reviewed public domain appears in the package's checked declarations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewDomainUsePosition {
    Parameter,
    Result,
    Field,
    Predicate,
}

/// A checked declaration site that references a public domain.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewDomainUse {
    pub owner: PackageReviewNominalIdentity,
    pub position: PackageReviewDomainUsePosition,
    pub at_boundary_or_service: bool,
}

/// Evaluated access rules from a domain's `access Policy` clause.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewDomainAccessPlan {
    /// The named `AccessPolicy` implementation whose `plan` returned these rules.
    pub policy: PackageReviewNominalIdentity,
    /// Reader rules; rows intersect. An empty caller list denies the region.
    pub readers: Vec<PackageReviewDomainAccessCallerRule>,
    /// Writer rules; rows intersect. An empty caller list denies the region.
    pub writers: Vec<PackageReviewDomainAccessCallerRule>,
    /// Whole-subject consumer rules; rows intersect. An empty row denies all consumers.
    pub consumers: Vec<Vec<PackageReviewDomainAccessCaller>>,
    /// Optional automatic scope-exit cleanup machine authorized by every consumer row.
    pub auto_cleanup: Option<PackageReviewDomainAccessCaller>,
    /// Per-field access requirements (`None` means `Inaccessible`).
    pub observations: Vec<PackageReviewDomainFieldObservation>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewDomainAccessRegion {
    Subject,
    Field {
        case_name: Option<String>,
        field_name: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewDomainAccessCaller {
    pub route: PackageReviewDomainEstablishmentRoute,
    /// Full canonical callable identity when static arguments specialize the declaration.
    pub application: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewDomainAccessCallerRule {
    pub region: PackageReviewDomainAccessRegion,
    pub callers: Vec<PackageReviewDomainAccessCaller>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewDomainFieldObservation {
    pub case_name: Option<String>,
    pub field_name: String,
    /// `None` means `Inaccessible`.
    pub demand: Option<PackageReviewDomainObservationDemand>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewDomainAccessExposure {
    Exported,
    BindingPrivate,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewDomainExternalRead {
    None,
    Read,
    Take,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewDomainObservationDemand {
    Stable {
        read: bool,
        take: bool,
        write: bool,
        swap: bool,
        exposure: PackageReviewDomainAccessExposure,
    },
    External {
        read: PackageReviewDomainExternalRead,
        write: bool,
        exposure: PackageReviewDomainAccessExposure,
    },
    Atomic {
        load: bool,
        store: bool,
        fetch_add: bool,
        fetch_sub: bool,
        fetch_xor: bool,
        fetch_or: bool,
        fetch_and: bool,
        swap: bool,
        compare_exchange: bool,
        compare_exchange_once: bool,
        try_exchange: bool,
        try_exchange_once: bool,
        exposure: PackageReviewDomainAccessExposure,
    },
}

pub use language_core::DomainClassification as PackageReviewDomainClassification;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewDomainSemanticRole {
    DenotationDimension,
    ArithmeticPolicy,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewDomainEstablishmentKind {
    CheckedRequirement,
    BoundaryRequirement,
    ExactMachine,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewDomainEstablishmentRoute {
    CheckedRequirement {
        trait_identity: PackageReviewNominalIdentity,
        requirement_identity: PackageReviewNominalIdentity,
    },
    BoundaryRequirement {
        trait_identity: PackageReviewNominalIdentity,
        requirement_identity: PackageReviewNominalIdentity,
    },
    ExactMachine {
        machine_identity: PackageReviewNominalIdentity,
    },
}

impl PackageReviewDomainEstablishmentRoute {
    pub const fn kind(&self) -> PackageReviewDomainEstablishmentKind {
        match self {
            Self::CheckedRequirement { .. } => {
                PackageReviewDomainEstablishmentKind::CheckedRequirement
            }
            Self::BoundaryRequirement { .. } => {
                PackageReviewDomainEstablishmentKind::BoundaryRequirement
            }
            Self::ExactMachine { .. } => PackageReviewDomainEstablishmentKind::ExactMachine,
        }
    }
}

// Nominal declaration identities, toolchain digests, and dependency exposure.
//
// `write_framed_identity` writes length-prefixed (`len:label`) identities.
// `PackageReviewNominalOwner::Unresolved` marks references with no source or
// compiler owner so checks reject them; `validate_resolved` requires a
// non-empty path and a resolved owner.

pub fn write_framed_identity<'a>(
    writer: &mut impl std::fmt::Write,
    label: &str,
    children: impl IntoIterator<Item = &'a str>,
) -> std::fmt::Result {
    write!(writer, "{}:{label}", label.len())?;
    for child in children {
        write!(writer, "{}:{child}", child.len())?;
    }
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PackageReviewToolchainSourceIdentity {
    pub digest: [u8; 32],
}

impl PackageReviewToolchainSourceIdentity {
    field_projection_accessors!(valued digest: [u8; 32]);
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewNominalOwner {
    Package(PackageKeyIdentity),
    ToolchainSource(PackageReviewToolchainSourceIdentity),
    Unresolved,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewNominalIdentity {
    pub owner: PackageReviewNominalOwner, // Must not be `Unresolved` in validated evidence.
    pub path: String,                     // Must be non-empty in validated evidence.
}

impl PackageReviewNominalIdentity {
    field_projection_accessors!(copied owner: PackageReviewNominalOwner);

    pub fn path(&self) -> &str {
        &self.path
    }

    pub(crate) fn validate_resolved(&self) -> Result<(), &'static str> {
        if self.path.is_empty() || self.owner == PackageReviewNominalOwner::Unresolved {
            Err("named type identity is empty or unresolved")
        } else {
            Ok(())
        }
    }
}

/// A boundary service identity: its declaration plus optional normalized type arguments.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewServiceIdentity {
    pub declaration: PackageReviewNominalIdentity,
    pub application: Option<self::PackageReviewTypeIdentity>, // When `Some`, must name `declaration` as its applied trait receiver.
}

impl From<PackageReviewNominalIdentity> for PackageReviewServiceIdentity {
    fn from(declaration: PackageReviewNominalIdentity) -> Self {
        Self {
            declaration,
            application: None,
        }
    }
}

impl PackageReviewServiceIdentity {
    pub fn owner(&self) -> PackageReviewNominalOwner {
        self.declaration.owner()
    }
    pub fn path(&self) -> &str {
        self.declaration.path()
    }
    pub(crate) fn validate_resolved(&self) -> Result<(), &'static str> {
        self.declaration.validate_resolved()?;
        if self.application.as_ref().is_some_and(|application| {
            !self
                .declaration
                .matches_applied_trait_declaration(&application.canonical)
        }) {
            return Err(
                "applied service identity does not name its declared receiver and complete arguments",
            );
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewSemanticDependencyExposure {
    PrivateImplementation,
    PublicInterface,
}

pub type PackageReviewSemanticDependencyKind = semantic_vocabulary::SemanticDependencyKind;

// Semantic-binding review proposals paired with their checked service schemas.
//
// Schemas and permission rows here are proposals, not grants: consumer scoping
// strips them outside root builds, and accepting a binding still requires full
// recompilation and explicit project approval.

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SemanticBindingReviewCandidate {
    binding: AcceptedSemanticBinding,
    service_schema: ServiceSchema,
}

impl SemanticBindingReviewCandidate {
    pub fn new(binding: AcceptedSemanticBinding, service_schema: ServiceSchema) -> Self {
        debug_assert_eq!(
            binding.normalized_schema_digest(),
            service_schema.identity_digest(),
        );
        Self {
            binding,
            service_schema,
        }
    }

    field_projection_accessors!(borrowed binding: &AcceptedSemanticBinding);
    field_projection_accessors!(borrowed service_schema: &ServiceSchema);
}

// Directly referenced declarations and types passed through another API have
// different dependency rules: a passed type commits to its supplier's checked
// sources without granting direct import access.

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicySemanticDependencyConsumer {
    Callable(PackageReviewNominalIdentity),
    PackageImplementation,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicySemanticDependency {
    Declaration {
        consumer: PackagePolicySemanticDependencyConsumer,
        dependency: PackageReviewNominalIdentity,
        exposure: PackageReviewSemanticDependencyExposure,
        kind: PackageReviewSemanticDependencyKind,
    },
    CarriedType {
        dependency: PackageReviewNominalIdentity,
        supplier_sources: PackageSourceConsumptionCommitment,
        exposure: PackageReviewSemanticDependencyExposure,
    },
}

impl PackagePolicySemanticDependency {
    pub fn dependency(&self) -> &PackageReviewNominalIdentity {
        match self {
            Self::Declaration { dependency, .. } | Self::CarriedType { dependency, .. } => {
                dependency
            }
        }
    }

    pub fn exposure(&self) -> PackageReviewSemanticDependencyExposure {
        match self {
            Self::Declaration { exposure, .. } | Self::CarriedType { exposure, .. } => *exposure,
        }
    }
}

// Target scope declared on a reviewed callable (`PackagePolicyTargetContext`).
//
// A review covers every declared leaf, including inactive target-specific ones,
// so each leaf keeps its own target tag. Unlisted tags are allowed for pure
// bodies, while physical bindings still require a known target profile.

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicyTargetContext {
    TargetIndependent,
    TargetMember { target: String }, // Must be non-empty; may name an inactive or uncatalogued target for pure leaves.
}

impl PackagePolicyTargetContext {
    pub(crate) fn validate_canonical_structure(&self) -> Result<(), &'static str> {
        if let Self::TargetMember { target } = self
            && target.is_empty()
        {
            return Err("declared target member has an empty target tag");
        }
        Ok(())
    }
}
