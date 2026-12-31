// External executable supply policy records pairing foreign bindings with their
// evaluated Build producer and fulfilled requirement.
//
// We retain only the normalized target, locator or syscall number, producer
// identity, and lossless callable signature (`signatures`), never evaluation
// receipts or executable artifacts. Structural checks live in `validation`.

mod signatures;
mod validation;
use super::{PackageReviewForeignLocator, PackageReviewNominalIdentity};
use crate::record::accessors::field_projection_accessors;
use semantic_vocabulary::PackageKeyIdentity;
pub use signatures::{PackagePolicyExternalCallableSignature, PackagePolicyExternalRequirement};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyEvaluatedBindingProducer {
    pub declaration: PackageReviewNominalIdentity, // Must be resolved; owner matches `package` when `package` is `Some`.
    pub package: Option<PackageKeyIdentity>,
    pub callable_identity: String, // Must be non-empty.
}

impl PackagePolicyEvaluatedBindingProducer {
    field_projection_accessors!(borrowed declaration: &PackageReviewNominalIdentity);
    field_projection_accessors!(copied package: Option<PackageKeyIdentity>);

    pub fn callable_identity(&self) -> &str {
        &self.callable_identity
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicyExternalBinding {
    NormalizedImport {
        target: String,
        locator: PackageReviewForeignLocator,
        producer: PackagePolicyEvaluatedBindingProducer,
    },
    NormalizedSyscall {
        target: String,
        number: i64,
        producer: PackagePolicyEvaluatedBindingProducer,
    },
    Syscall {
        number: i64,
    },
    CompilerIntrinsic,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyExternalExecutableSupply {
    pub(crate) callable: PackageReviewNominalIdentity,
    pub(crate) target_context: crate::record::PackagePolicyTargetContext,
    pub(crate) signature: PackagePolicyExternalCallableSignature,
    pub(crate) requirement: PackagePolicyExternalRequirement,
    pub(crate) binding: PackagePolicyExternalBinding,
}

impl PackagePolicyExternalExecutableSupply {
    pub fn new(
        callable: PackageReviewNominalIdentity,
        target_context: crate::record::PackagePolicyTargetContext,
        signature: PackagePolicyExternalCallableSignature,
        requirement: PackagePolicyExternalRequirement,
        binding: PackagePolicyExternalBinding,
    ) -> Self {
        Self {
            callable,
            target_context,
            signature,
            requirement,
            binding,
        }
    }

    field_projection_accessors!(borrowed target_context: &crate::record::PackagePolicyTargetContext);
    field_projection_accessors!(borrowed callable: &PackageReviewNominalIdentity);
    field_projection_accessors!(borrowed signature: &PackagePolicyExternalCallableSignature);
    field_projection_accessors!(borrowed requirement: &PackagePolicyExternalRequirement);
    field_projection_accessors!(borrowed binding: &PackagePolicyExternalBinding);
}
