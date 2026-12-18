// Data model for closed conformance applications, const argument encodings, and realization rows.

use crate::record::{PackageReviewNominalIdentity, PackageReviewTypeIdentity};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyClosedConformanceApplication {
    pub declaration: PackageReviewNominalIdentity,
    pub lifetime_arguments: Vec<u32>, // Ordinals into the containing policy's ordered binder telescope.
    pub type_arguments: Vec<PackageReviewTypeIdentity>, // Declaration telescope order.
    pub const_arguments: Vec<PackagePolicyConformanceConstArgument>, // Declaration telescope order, keeping independent const carriers.
    pub machine_arguments: Vec<PackageReviewNominalIdentity>,
    pub trait_identity: PackageReviewNominalIdentity,
    pub trait_lifetime_arguments: Vec<u32>, // Ordinals into the containing policy's ordered binder telescope.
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
