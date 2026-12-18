// Canonical type identities, signature and callback parameters, and declaration-ordered conformance bounds.

use crate::record::PackageReviewNominalIdentity;

use crate::record::accessors::field_projection_accessors;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewTypeIdentity {
    pub canonical: String, // Length-prefixed canonical type-identity encoding.
}

impl PackageReviewTypeIdentity {
    pub fn canonical(&self) -> &str {
        &self.canonical
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewPropositionParameterSignature {
    pub(crate) parameters: Vec<PackageReviewPropositionParameterValue>,
}

impl PackageReviewPropositionParameterSignature {}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct PackageReviewPropositionParameterValue {
    pub(crate) type_identity: PackageReviewTypeIdentity,
    pub(crate) is_const: bool,
    pub(crate) is_mutable: bool,
}

impl PackageReviewPropositionParameterValue {}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewSignatureParameter {
    pub name: String,
    pub type_identity: PackageReviewTypeIdentity,
    pub is_const: bool,
    pub is_mutable: bool,
}

impl PackageReviewSignatureParameter {
    crate::record::accessors::signature_parameter_accessors!();
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewNativeCallbackParameter {
    pub name: String, // Must not collide with ordinary formal parameter names.
    pub binder: String,
    pub native_ordinal: u32, // Zero-based position in the native ABI parameter list.
}

impl PackageReviewNativeCallbackParameter {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn binder(&self) -> &str {
        &self.binder
    }

    field_projection_accessors!(copied native_ordinal: u32);
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewConformanceBound {
    pub binder_ordinal: u32, // Dense, declaration-ordered starting at 0.
    pub trait_identity: PackageReviewNominalIdentity,
    pub trait_lifetime_arguments: Vec<u32>,
    pub arguments: Vec<PackageReviewTypeIdentity>,
}

impl PackageReviewConformanceBound {
    field_projection_accessors!(copied binder_ordinal: u32);
    field_projection_accessors!(borrowed trait_identity: &PackageReviewNominalIdentity);
    field_projection_accessors!(sliced trait_lifetime_arguments: &[u32]);
    field_projection_accessors!(sliced arguments: &[PackageReviewTypeIdentity]);
}
