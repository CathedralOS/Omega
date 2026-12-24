// We define the target-neutral interface tables carried by a `TerminalModule`:
// boundary machine declarations (`boundary_machines`), callback and calling-ABI
// records (`callbacks`), external provider contracts and closed conformances
// (`provider_contracts`), service schemas and reach ceilings
// (`service_contracts`), module-wide interface queries (`queries`), and the
// `ProgramInterfaces` aggregate (`declarations`).
//
// Every submodule here describes portable Psi contracts and validation helpers
// shared between source-to-psi publication, the Psi interpreter, and
// psi-to-code lowering. Target-specific ABI layouts, calling conventions, and
// object emission belong in `psi-to-code`.

mod boundary_machines;
mod callbacks;
mod declarations;
mod provider_contracts;
mod queries;
mod service_contracts;

pub(crate) use callbacks::result_regions;
pub use callbacks::{
    callback_application, callback_declarations, calling_policies, installed_interrupt,
};
pub(crate) use provider_contracts::{
    application_demands, applications, conformances, external_providers, numeric_intrinsics,
    providers,
};
pub use service_contracts::service_schemas;
pub(crate) use service_contracts::{reach_applications, services};

pub use application_demands::TerminalBoundaryApplicationDemands;
pub use declarations::ProgramInterfaces;
pub use external_providers::{
    ExternalProviderConformance, ExternalProviderOwner, ExternalRequirementSchema,
};
pub use numeric_intrinsics::validate_numeric_intrinsic_signature;
pub use result_regions::ReferenceResultShape;

pub use applications::{
    BoundaryApplication, BoundaryApplicationArgument, BoundaryApplicationCandidate,
    BoundaryOperatorRequirement, BoundaryTypeIdentity, TerminalBoundaryApplicationDemand,
};
pub use boundary_machines::{
    BoundaryContentGuarantee, BoundaryDeclarationRole, BoundaryLifetimeDependency,
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind,
    BoundaryReferenceDestination, BoundaryReferenceOutput, BoundaryStructuralResultDeclaration,
    CheckedBoundaryCallable, CheckedBoundaryExecution, ContentConservationGuarantee,
    LifetimeMember, ProgramLocalRootIntroductionSchema, ScalarDomainRequirement,
    StructuralDomainRequirement, find_boundary_machine,
};
pub use conformances::{
    ClosedConformanceApplication, ClosedConformanceApplicationCommitment,
    ClosedConformanceCallableResult, ClosedConformanceParameterBinding,
    ClosedConformanceParameterKind, ClosedConformanceRealizationCallable, ClosedConformanceRow,
    ClosedConformanceSchema, ClosedConformanceSchemaKind, ClosedConformanceStaticApplication,
    DeclaredResultLifetime, closed_conformance_application_commitment,
    closed_conformance_application_report_fingerprint,
};
pub use providers::{
    ProviderCandidateConformance, ProviderInstanceRequirements, ProviderParameterRefinement,
    ProviderRefinement, ProviderSignature, ProviderSignatureParameter, RequiredProviderInstance,
};
pub use reach_applications::{
    ClosedForwardedBoundaryCall, ClosedForwardedCall, ClosedReachApplication, ClosedReachArgument,
    ClosedReachCall, ClosedReachCallApplication, ClosedReachCapture, ClosedReachMachineBinding,
    ClosedReachParameter, ClosedReachSchema, ClosedWriteFrameDependency,
    closed_reach_template_commitment,
};
pub use services::{InstallationReachDependency, ServiceDeclaration, TerminalRootServiceReach};
