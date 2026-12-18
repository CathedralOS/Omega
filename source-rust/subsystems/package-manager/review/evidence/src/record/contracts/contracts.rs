// Stable contract, expression, proposition, and public constant vocabulary for
// package review records. We keep every semantic term in its own nominal and
// canonical-type representation here so downstream policy diffing and
// validation never reach back into compiler ASTs or replay receipts.
//
// Public constants live alongside contracts because a target-dependent const
// initializer is itself a contract expression (`PackageReviewContractExpression`).

mod callable_contracts;
mod expressions;
mod propositions;

use crate::record::accessors::field_projection_accessors;
use crate::record::{PackageReviewNominalIdentity, PackageReviewTypeIdentity};
pub use callable_contracts::{
    PackageReviewCallableContract, PackageReviewContractFact, PackageReviewResultCaseIdentity,
    PackageReviewSynchronousInvocation,
};
#[cfg(any(test, feature = "full-policy-recovery"))]
pub(crate) use expressions::PackageReviewContractEvidenceTerm;
pub use expressions::{
    PackageReviewArithmeticDomain, PackageReviewByteSequencePredicate, PackageReviewCallableSupply,
    PackageReviewCastForm, PackageReviewConstructorField, PackageReviewContractBinaryOperator,
    PackageReviewContractCallTarget, PackageReviewContractExpression, PackageReviewContractKind,
    PackageReviewContractOperatorMeaning, PackageReviewContractStaticArgument,
    PackageReviewContractUnaryOperator, PackageReviewFloatLiteral, PackageReviewLayoutQueryKind,
    PackageReviewMatchArm, PackageReviewMatchField, PackageReviewMatchFieldAction,
    PackageReviewMatchPattern, PackageReviewOperatorCoordinate, PackageReviewReferenceAccess,
};
pub(crate) use expressions::{
    PackageReviewAtomicLoadOrdering, PackageReviewContractEvidenceArgument,
    PackageReviewOperatorRealization,
};
#[cfg(any(test, feature = "full-policy-recovery"))]
pub(crate) use propositions::PackageReviewPropositionBinderArgument;
pub use propositions::{PackageReviewEvidenceInterface, PackageReviewEvidenceRequirement};
pub(crate) use propositions::{
    PackageReviewPropositionApplication, PackageReviewPropositionBinder,
    PackageReviewPropositionBinderArgumentKind, PackageReviewPropositionBinderKind,
    PackageReviewPropositionBinderValue, PackageReviewPropositionParameterApplication,
    PackageReviewPropositionShape, PackageReviewPublicPropositionBody,
};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewConstShape {
    pub identity: PackageReviewNominalIdentity,
    pub declared_type: PackageReviewTypeIdentity,
    pub meaning: PackageReviewConstMeaning,
}

// Keep folded scalars distinct from target-dependent initializers so evaluating
// on one host never erases the fact that another target could produce a
// different value.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewConstMeaning {
    Evaluated(String), // Canonical encoding of the evaluated constant value.
    TargetDependent(self::expressions::PackageReviewContractExpression),
}

impl PackageReviewConstShape {
    field_projection_accessors!(borrowed identity: &PackageReviewNominalIdentity);
    field_projection_accessors!(borrowed declared_type: &PackageReviewTypeIdentity);
}
