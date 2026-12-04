/*
Stable, inert review evidence vocabulary and canonical policy-row model emitted
by compiler-owned projection.

This module owns the value shapes (`PackageReviewEvidence`,
`PackagePolicyBaseline`, `PackagePolicyRow`, and all domain, contract, callable,
provider, and representation records) together with their structural invariant
validators. It never inspects live compiler state, encodes persistence bytes, or
grants package admission.
*/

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
    PackageReviewConstMeaning, PackageReviewConstShape, PackageReviewContractBinaryOperator,
    PackageReviewContractCallTarget, PackageReviewContractExpression, PackageReviewContractFact,
    PackageReviewContractKind, PackageReviewContractOperatorMeaning,
    PackageReviewContractStaticArgument, PackageReviewContractUnaryOperator,
    PackageReviewEvidenceInterface, PackageReviewEvidenceRequirement, PackageReviewFloatLiteral,
    PackageReviewLayoutQueryKind, PackageReviewMatchArm, PackageReviewMatchField,
    PackageReviewMatchFieldAction, PackageReviewMatchPattern, PackageReviewOperatorCoordinate,
    PackageReviewReferenceAccess, PackageReviewResultCaseIdentity,
    PackageReviewSynchronousInvocation,
};
pub(crate) use contracts::{
    PackageReviewAtomicLoadOrdering, PackageReviewContractEvidenceArgument,
    PackageReviewOperatorRealization, PackageReviewPropositionApplication,
    PackageReviewPropositionBinder, PackageReviewPropositionBinderArgumentKind,
    PackageReviewPropositionBinderKind, PackageReviewPropositionBinderValue,
    PackageReviewPropositionEvidence, PackageReviewPropositionParameterApplication,
    PackageReviewPropositionShape, PackageReviewPublicPropositionBody,
};
#[cfg(any(test, feature = "full-policy-recovery"))]
pub(crate) use contracts::{
    PackageReviewConstructorField, PackageReviewContractEvidenceTerm,
    PackageReviewPropositionBinderArgument,
};
pub(crate) use package::{
    PackagePolicyBoundaryApplicationDemand, PackagePolicyCallableConformance,
    PackagePolicyProviderFamily, PackagePolicyServiceProgressRoute,
    PackageReviewBoundaryApplicationArgument, PackageReviewProviderFamilyCoverage,
    PackageReviewProviderSelectionAuthority, PackageReviewSymbolicBoundaryApplicationArgument,
};
pub use package::{
    PackagePolicyBoundaryApplicationRealization, PackagePolicyBoundaryApplications,
    PackagePolicyBoundaryRealization, PackagePolicyCallable, PackagePolicyCallableRole,
    PackagePolicyCallables, PackagePolicyProviderBinding, PackagePolicyProviderEvaluatedSyscall,
    PackagePolicyProviderPlan, PackagePolicyProviderRow, PackagePolicySelectedProviders,
    PackagePolicyServiceAuthority, PackagePolicyServiceMethod, PackagePolicyServiceReachDependency,
    PackagePolicyServiceSignature, PackagePolicyTerminalPermission,
    PackagePolicyTerminalPermissions, PackagePolicyTerminalService,
    PackageReviewBoundaryApplication, PackageReviewCheckedServiceReach,
    PackageReviewCompilerIntrinsicExecution, PackageReviewProviderGrantSelectorKind,
    PackageReviewSelectedInstallationReach,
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
    PackagePolicyMachineParameterContract, PackagePolicyPublicApi, PackagePolicyTraitRequirement,
    PackagePolicyTraitShape, PackagePolicyTypeAlias, PackagePolicyTypeParameter,
    PackagePolicyTypeParameterKind,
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
    PackageReviewReturnedBorrowOrigin, PackageReviewSignatureParameter,
    PackageReviewTraitCompositionKind, PackageReviewTraitParent, PackageReviewTypeIdentity,
};
pub(crate) use signatures::{
    PackagePolicyExternalBinding, PackagePolicyExternalCallableSignature,
    PackagePolicyExternalExecutableSupply, PackagePolicyExternalRequirement,
    PackageReviewExternalCallableParameter, PackageReviewPropositionParameterSignature,
    PackageReviewRequirementRealization,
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

// Callable behavior meaning without implementation locations or proof receipts.
//
// `PackagePolicyInferredCrash::Unknown` indicates the checked local dependency
// graph did not yield a closed summary; `Complete` records a conservative,
// complete cause set rather than proof that each cause occurs.

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyCapabilityFlow {
    pub(crate) capability: PackageReviewNominalIdentity,
    pub(crate) kind: psi_effect_contracts::CapabilityFlowKind,
}

impl PackagePolicyCapabilityFlow {
    field_projection_accessors!(borrowed capability: &PackageReviewNominalIdentity);
    field_projection_accessors!(copied kind: psi_effect_contracts::CapabilityFlowKind);
    pub(crate) fn compare_canonical(&self, other: &Self) -> std::cmp::Ordering {
        self.capability
            .cmp(&other.capability)
            .then_with(|| self.kind_tag().cmp(&other.kind_tag()))
    }
    fn kind_tag(&self) -> u8 {
        match self.kind {
            psi_effect_contracts::CapabilityFlowKind::Uses => 0,
            psi_effect_contracts::CapabilityFlowKind::Returns => 1,
            psi_effect_contracts::CapabilityFlowKind::Acquires => 2,
            psi_effect_contracts::CapabilityFlowKind::Stores => 3,
            psi_effect_contracts::CapabilityFlowKind::Derives => 4,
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
    pub alternative_guards: Vec<PackagePolicyCrashGuard>,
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

// Stable public-data evidence.
//
// `PackageReviewDataKind::Quotient` records the carrier family plus relation
// declaration; the proof implementation that licensed formation is not API
// identity. The properties record retains the declaration's multiplicity.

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

// Stable public-domain evidence.
//
// `PackageReviewDomainSemanticRole` records closed compiler semantic roles
// without exporting compiler-private semantic-domain IDs across the canonical
// package-review boundary. `PackageReviewDomainEstablishmentRoute` records
// inert issuer identity without inventing traits for concrete machines or
// granting invocation/admission.

/// Domains required in addition to the declaration's own predicates and issuer routes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackageReviewDomainRequirements {
    /// Earlier reviews retained alias declarations without applications or inherited issuance.
    Legacy(Option<Vec<PackageReviewNominalIdentity>>),
    Inherited(Vec<PackageReviewDomainAtom>),
    Alias(Vec<PackageReviewDomainAtom>),
}

/// Satisfying a domain requires every atom. Each atom independently admits
/// any one of its named issuer routes.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewDomainAtom {
    pub declaration: PackageReviewNominalIdentity,
    /// The checked carrier and indices, in the declaration’s parameter order.
    pub arguments: Vec<PackageReviewTypeIdentity>,
    /// Omission permits any issuer. An empty list permits none.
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

/// One checked declaration site mentioning a reviewed public domain.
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
    /// Authored per-field observation demands (`None` is `Inaccessible`).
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

// Nominal declaration identity, toolchain source digests, and semantic
// dependency exposure vocabulary.
//
// `write_framed_identity` formats length-prefixed semantic identities
// (`len:label`) independent of source capture or persistence envelopes.
// `PackageReviewNominalOwner::Unresolved` surfaces any nominal reference that
// checked lowering retained without an authored source owner or mandatory
// compiler derivation origin so admission rejects it; `validate_resolved`
// enforces non-empty path + resolved owner across all record families.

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
    pub owner: PackageReviewNominalOwner,
    pub path: String,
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

/// One boundary effect. Its original declaration establishes ownership, while
/// an applied declaration also retains the compiler's normalized static inputs.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewServiceIdentity {
    pub declaration: PackageReviewNominalIdentity,
    pub application: Option<self::PackageReviewTypeIdentity>,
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

// Compiler-issued semantic-binding proposals paired with their exact checked
// service schemas (`SemanticBindingReviewCandidate`).
//
// The schema and any hosted permission rows are review proposals, not grants:
// permissions bind exact requirement identities to the compiler's hosted-leaf
// classifications, consumer scoping removes them from non-root/build inputs,
// and the resulting binding still requires complete checked recompilation and
// the project's explicit policy decision.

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

// A declaration selected by source and a nominal carried through another API
// have different dependency contracts. A carried type commits to its supplier's
// whole checked source occurrence without granting source selection.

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

// Authored deployment scope of a disclosed callable (`PackagePolicyTargetContext`).
//
// One activation reviews every authored leaf, including inactive private
// external supplies, so its selected target cannot stand in for each leaf's
// authored target. Uncatalogued tags remain valid inert disclosure for pure
// bodies, whereas a physical binding still requires a catalogued profile.

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicyTargetContext {
    TargetIndependent,
    TargetMember { target: String },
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
