// Complete selected conformance application (`PackagePolicyClosedConformanceApplication`),
// independent of compiler replay receipts.
//
// Lifetime ordinals refer to the containing policy's ordered binder telescope,
// and static argument categories preserve their order within the named
// declaration's telescope (including independently typed const carriers).

use crate::record::{PackageReviewNominalIdentity, PackageReviewTypeIdentity};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyClosedConformanceApplication {
    pub declaration: PackageReviewNominalIdentity,
    pub lifetime_arguments: Vec<u32>,
    pub type_arguments: Vec<PackageReviewTypeIdentity>,
    pub const_arguments: Vec<PackagePolicyConformanceConstArgument>,
    pub machine_arguments: Vec<PackageReviewNominalIdentity>,
    pub trait_identity: PackageReviewNominalIdentity,
    pub trait_lifetime_arguments: Vec<u32>,
    pub trait_arguments: Vec<PackageReviewTypeIdentity>,
    pub rows: Vec<PackagePolicyConformanceRow>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicyConformanceConstArgument {
    Evaluated {
        parameter_carrier: PackageReviewTypeIdentity,
        declared_carrier: PackageReviewTypeIdentity,
        canonical_value_encoding: String,
    },
    CallerExpression {
        parameter_carrier: PackageReviewTypeIdentity,
        expression: PackageReviewTypeIdentity,
    },
    CallerBinder {
        parameter_carrier: PackageReviewTypeIdentity,
        binder: PackageReviewNominalIdentity,
        binder_carrier: PackageReviewTypeIdentity,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyConformanceRow {
    pub declaring_trait: PackageReviewNominalIdentity,
    pub requirement: PackageReviewNominalIdentity,
    pub realization_machine: PackageReviewNominalIdentity,
    pub realization_state: PackageReviewNominalIdentity,
}

impl PackagePolicyConformanceRow {}
