// Stable type, callable, trait, conformance, and external-supply signature vocabulary.
//
// We group the inert signature records into five submodules: `signature_vocabulary`
// owns canonical type identities, formal/callback parameters, and conformance bounds;
// `traits` owns trait parents, returned-borrow origins, and parameter qualifications;
// `callables` owns checked-body requirement realizations; `external_supply` owns
// raw foreign locators and external parameters; and `external_policy` owns full
// external executable supply rows and their structural validator.

use super::PackageReviewNominalIdentity;

mod callables;
mod external_policy;
pub(crate) mod external_supply;
mod signature_vocabulary;
mod traits;

pub(crate) use callables::PackageReviewRequirementRealization;

pub use external_policy::PackagePolicyEvaluatedBindingProducer;
pub(crate) use external_policy::{
    PackagePolicyExternalBinding, PackagePolicyExternalCallableSignature,
    PackagePolicyExternalExecutableSupply, PackagePolicyExternalRequirement,
};

pub(crate) use external_supply::PackageReviewExternalCallableParameter;
pub use external_supply::PackageReviewForeignLocator;

pub(crate) use signature_vocabulary::PackageReviewPropositionParameterSignature;
#[cfg(any(test, feature = "full-policy-recovery"))]
pub(crate) use signature_vocabulary::PackageReviewPropositionParameterValue;
pub use signature_vocabulary::{
    PackageReviewConformanceBound, PackageReviewNativeCallbackParameter,
    PackageReviewSignatureParameter, PackageReviewTypeIdentity,
};

pub use traits::{
    PackageReviewBorrowOrigin, PackageReviewParameterQualification,
    PackageReviewReturnedBorrowOrigin,
};
pub use traits::{PackageReviewTraitCompositionKind, PackageReviewTraitParent};
