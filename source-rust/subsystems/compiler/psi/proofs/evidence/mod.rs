// Domain-specific proof and contract records stored inside `Psi`. Each
// submodule owns one slice of checked evidence so callers can pull in just the
// record family they need, while this file re-exports the whole surface flat:
// - `content`: content-conservation claims, partition compositions, and lineage.
// - `contracts`: `MachineContract` headers, write frames, crash buckets, and
//   outcome-specific ensures/call evidence.
// - `declarations`: transparent scalar predicate definitions, proposition
//   declarations, evidence terms, and contract lanes.
// - `operation_crash_contracts`: per-operation crash routes and continuations.
// - `outputs`: proof-output call tables and static requirement dispatch.
// - `recursion`: structural-subterm ranking components for recursive proofs.
// - `scalar_block_invariants`: loop-header predicates and arrival obligations.
// - `values`: proof-only float-meaning values, projections, and equalities.

pub(crate) mod content;
pub(crate) mod contracts;
pub(crate) mod declarations;
pub(crate) mod operation_crash_contracts;
pub(crate) mod outputs;
pub(crate) mod recursion;
pub(crate) mod scalar_block_invariants;
pub(crate) mod values;

pub use content::{
    ClaimContentProjection, ContentBackingAddressTransport, ContentBodyProjectionSubstitution,
    ContentBoundaryBodyRequirement, ContentClaimAddress, ContentClaimProjection, ContentEntryClaim,
    ContentIdentityReshuffle, ContentLineageStep, ContentPartitionComposition,
    ContentPlaceSubstitution, ContentTransformationCustody, ContentTransformationDerivation,
};
pub use contracts::{
    ContractClause, CrashPredicateTerm, CrashRouteBucket, CrashRouteGuard, MachineContract,
    OutcomeSpecificCallArgumentSubstitution, OutcomeSpecificCallEvidence,
    OutcomeSpecificCallEvidenceValidity, OutcomeSpecificCallResultSubstitution,
    OutcomeSpecificEnsure, OutcomeSpecificEvidence, OutcomeSpecificEvidenceUse,
    OutcomeSpecificGuard, PublishedWriteFrame, RuntimeDomainMembership,
};
pub use declarations::{
    EvidenceArgumentSubject, EvidenceCallableOwner, EvidenceContractLane, EvidenceContractLaneKind,
    EvidenceInterfaceIdentity, EvidenceProjectionIdentity, EvidenceRequirementIdentity,
    EvidenceTermDeclaration, MathematicalPredicateBody, PropositionApplicationIdentity,
    PropositionBinderArgumentIdentity, PropositionBinderArgumentKind, PropositionBinderDeclaration,
    PropositionBinderKind, PropositionDeclaration, PropositionEvidence, ScalarPredicateDefinition,
};
pub use operation_crash_contracts::TerminalOperationCrashContract;
pub use outputs::{
    EvidenceCallableTarget, ProofOutput, ProofOutputCall, ProofOutputEvidenceArgument,
    ProofOutputRuntimeCall, ProofOutputRuntimeResult, StaticRequirementDispatch,
};
pub use recursion::{
    TerminalProofRankingRelation, TerminalProofRecursiveCallSite, TerminalProofRecursiveComponent,
    TerminalProofRecursiveEdge, TerminalProofRecursiveField, TerminalProofRecursiveMember,
    TerminalProofRecursiveTransitionLane, TerminalProofRecursiveType,
};
pub use scalar_block_invariants::{ScalarBlockInvariant, ScalarBlockInvariantArrival};
pub use values::{
    DirectBlockFloatParameter, DirectCallFloatResult, DirectMachineFloatParameter,
    DirectMachineFloatResult, DirectOperationFloatResult, DirectStructuralFloatLeaf,
    FloatMeaningEqualityProposition, FloatMeaningProjection, FloatMeaningProjectionOperation,
    FloatMeaningSource, FloatProjectionContractIdentity, FloatProjectionInput,
    FloatProjectionInputId, FloatSemanticApplication, FloatSemanticApplicationOperand,
    FloatSemanticContractIdentity, ProofOnlyValueType, ProofPropositionId, ProofValueDeclaration,
    ProofValueId,
};
