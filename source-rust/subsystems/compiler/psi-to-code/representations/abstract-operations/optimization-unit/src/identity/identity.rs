/*
A native receipt identifies the checked Psi program, the inputs Stage 02 used to
lower it and the accepted facts attached for target lowering. Changing the
target, selected reach, admitted scalar values or laid-out storage can change
the unit even when the Psi program is the same.

The seed constructor also accepts independently built abstract plans. Their
operands need a content identity of their own. Construction hashes the ordered
functions once and retains that digest with the read-only graph. Module and
fact attachment reuse it. Definitions, uses, effect links, edges and ownership
events are determined by construction from those same functions.
*/

use abstract_operations::{AbstractFunctionResult, CompletionClaimSource, ValueBinding};
use arena::NumericId;
use optimization_core::OptimizationUnitIdentity;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ContentAlgebra, ContentAlgebraKind, ContentConservation,
    ContentPlaceSegment, ContentPlaceVersion, ContentStructuralPlace, ContentTerm,
    IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatStructuralField, IntegerMathTerm,
    IntegerSign, IntegerType, IntegerValue, Proposition, ScalarTerm, ScalarType,
    StructuralCaseSubject, StructuralPlaceKind,
};
use terminal_psi::{
    BindingRelevance, ByteSequenceCarrier, ClaimContentProjection, ContentConservationGuarantee,
    CrashCause, CrashPredicateTerm, CrashRouteBucket, CrashRouteGuard, EntryClaim,
    EvidenceInterfaceIdentity, OutcomeSpecificCallEvidence, ProviderCandidateConformance,
    StructuralAccess, StructuralArgument, StructuralDomainRequirement, StructuralFieldDeclaration,
    StructuralFieldType, StructuralMultiplicity, StructuralOperationResult,
    StructuralParameterDeclaration, StructuralPathSegment, StructuralPlaceDeclaration,
    StructuralResultDeclaration, StructuralTypeDeclaration, StructuralTypeShape,
    TerminalAffineCleanupAction,
};

use crate::{AcceptedObligationFact, PsiOptimizationUnit};

use unit_encoding::CanonicalBytes;

pub(crate) fn scalar_receiving_identity_bytes(
    receiving: &crate::SourceCheckedScalarReceiving,
) -> Vec<u8> {
    let mut bytes = CanonicalBytes::collect();
    bytes.id(receiving.value);
    structural_encoding::encode_scalar_restriction(&mut bytes, &receiving.restriction);
    bytes.finish()
}

pub use unit_encoding::recompute_psi_optimization_unit_identity;

pub(crate) mod carrier_encoding;

pub(crate) mod proposition_encoding;

#[path = "structural_encoding/structural_encoding.rs"]
pub(crate) mod structural_encoding;

pub(crate) mod unit_encoding;

#[path = "operation_encoding/operation_encoding.rs"]
pub(crate) mod operation_encoding;

#[cfg(test)]
mod width_identity_tests;

#[cfg(test)]
mod float_meaning_identity_tests;

#[cfg(test)]
mod declaration_identity_tests;

#[cfg(test)]
mod unit_identity_tests;
