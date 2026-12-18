// We compute `OptimizationUnitIdentity`, the canonical content digest that
// seals a `PsiOptimizationUnit` for native receipts. It binds the checked Psi
// program, the Stage 02 lowering inputs (target, selected provider closure,
// admitted scalar values, structural storage geometry), the kept boundary and
// provider declarations, any attached accepted obligation facts, and a
// one-time digest of the ordered `AbstractFunction` list. Changing any of
// those inputs changes the unit identity even when the Psi program itself is
// unchanged.
//
// Because the seed constructor also accepts independently built abstract plans,
// construction hashes the ordered functions once in `unit_encoding::function_digest`
// and retains that digest alongside the read-only graph; module-context and
// fact attachment then reuse it rather than re-encoding every operation.

// Derived graph tables (scalar definitions, uses, effect links, CFG edges, and
// ownership events) are intentionally excluded from the hash because
// construction determines them completely from the ordered functions. Rows
// copied verbatim from the verified Terminal module (such as `structural_domains`,
// `services`, `callables`, and `identities`) are likewise already committed by
// `unit.psi`.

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
