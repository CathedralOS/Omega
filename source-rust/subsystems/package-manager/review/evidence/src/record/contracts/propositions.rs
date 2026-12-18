// Public proposition declarations, binder telescopes, evidence interfaces, and proposition applications.

use crate::record::PackageReviewContractExpression;
use crate::record::PackageReviewDataProperties;
use crate::record::PackageReviewNominalIdentity;
use crate::record::PackageReviewTypeIdentity;
use crate::record::accessors::field_projection_accessors;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(
    not(any(test, feature = "full-policy-recovery")),
    expect(
        dead_code,
        reason = "only full policy recovery constructs these wire variants"
    )
)]
pub(crate) enum PackageReviewPropositionBinderKind {
    Type,
    Const(PackageReviewTypeIdentity),
    Machine,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewPropositionBinder {
    pub(crate) kind: PackageReviewPropositionBinderKind,
    pub(crate) bounds: PackageReviewDataProperties,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(
    not(any(test, feature = "full-policy-recovery")),
    expect(
        dead_code,
        reason = "only full policy recovery constructs these wire variants"
    )
)]
pub(crate) enum PackageReviewPropositionBinderValue {
    Type(PackageReviewTypeIdentity),
    Machine(PackageReviewNominalIdentity),
    GenericBinder(u32),
    Integer(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum PackageReviewPropositionBinderArgumentKind {
    Type,
    Const,
    Machine,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct PackageReviewPropositionBinderArgument {
    pub(crate) kind: PackageReviewPropositionBinderArgumentKind,
    pub(crate) value: PackageReviewPropositionBinderValue,
}

impl PackageReviewPropositionBinderArgument {}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewEvidenceRequirement {
    pub declaring_trait: PackageReviewNominalIdentity,
    pub declaring_trait_lifetime_arguments: Vec<u32>,
    pub declaring_trait_arguments: Vec<PackageReviewTypeIdentity>,
    pub requirement: PackageReviewNominalIdentity,
}

impl PackageReviewEvidenceRequirement {}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewEvidenceInterface {
    pub trait_identity: PackageReviewNominalIdentity,
    pub lifetime_arguments: Vec<u32>,
    pub arguments: Vec<PackageReviewTypeIdentity>,
    pub requirements: Vec<PackageReviewEvidenceRequirement>,
}

impl PackageReviewEvidenceInterface {}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewPublicPropositionBody {
    Primitive,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewPropositionShape {
    pub(crate) identity: PackageReviewNominalIdentity,
    pub(crate) binders: Vec<PackageReviewPropositionBinder>,
    pub(crate) parameter_types: Vec<PackageReviewTypeIdentity>,
    pub(crate) body: PackageReviewPublicPropositionBody,
}

impl PackageReviewPropositionShape {
    field_projection_accessors!(borrowed identity: &PackageReviewNominalIdentity);
    field_projection_accessors!(sliced binders: &[PackageReviewPropositionBinder]);
    field_projection_accessors!(sliced parameter_types: &[PackageReviewTypeIdentity]);
    field_projection_accessors!(borrowed body: &PackageReviewPublicPropositionBody);
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewPropositionApplication {
    pub(crate) declaration: PackageReviewNominalIdentity,
    pub(crate) binders: Vec<PackageReviewPropositionBinder>, // Same length and kind order as `binder_arguments`.
    pub(crate) parameter_types: Vec<PackageReviewTypeIdentity>, // Same length as `arguments`.
    pub(crate) binder_arguments: Vec<PackageReviewPropositionBinderArgument>,
    pub(crate) arguments: Vec<PackageReviewContractExpression>,
}

impl PackageReviewPropositionApplication {}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewPropositionParameterApplication {
    pub(crate) binder_ordinal: u32, // Must resolve to a `BinderKind::Proposition` in the enclosing scope.
    pub(crate) arguments: Vec<PackageReviewContractExpression>,
}

impl PackageReviewPropositionParameterApplication {}
