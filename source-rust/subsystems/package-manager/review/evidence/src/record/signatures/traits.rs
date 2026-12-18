// Public trait parents, returned-borrow origins, and structural parameter domain qualifications.

use crate::record::PackageReviewNominalIdentity;

use crate::record::PackageReviewTypeIdentity;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PackageReviewTraitCompositionKind {
    Policy,
    ServiceReach,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageReviewTraitParent {
    pub kind: PackageReviewTraitCompositionKind,
    pub identity: PackageReviewNominalIdentity,
    pub lifetime_arguments: Vec<u32>,
    pub arguments: Vec<PackageReviewTypeIdentity>,
}

impl PackageReviewTraitParent {}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewReturnedBorrowOrigin {
    pub origin: PackageReviewBorrowOrigin,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewBorrowOrigin {
    Parameter { index: u32 }, // Indexes into structural parameter positions, not raw source parameters.
    Invocation { carrier: PackageReviewTypeIdentity },
    Projected(terminal_psi::DeclaredResultLifetime<terminal_psi::LifetimeMember>),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewParameterQualification {
    pub structural_index: u32, // Dense structural formal lane index.
    pub domain: PackageReviewNominalIdentity,
}

impl PackageReviewReturnedBorrowOrigin {
    pub fn from_lifetimes(
        groups: &[terminal_psi::DeclaredResultLifetime<terminal_psi::LifetimeMember>],
    ) -> Vec<Self> {
        use terminal_psi::BoundaryLifetimeDependency::{Referent, Stored};
        let mut origins = Vec::new();
        for group in groups {
            // Whole-parameter returns flatten to `BorrowOrigin::Parameter` so they share the
            // canonical encoding; any non-empty input or result member path stays `Projected`.
            if !Self::has_projected_paths(group) {
                for input in &group.inputs {
                    let (Referent { argument_index, .. } | Stored { argument_index, .. }) = input;
                    origins.push(Self {
                        origin: PackageReviewBorrowOrigin::Parameter {
                            index: *argument_index,
                        },
                    });
                }
            } else {
                origins.push(Self {
                    origin: PackageReviewBorrowOrigin::Projected(group.clone()),
                });
            }
        }
        if origins.len() > 1 && !origins.windows(2).all(|pair| pair[0] < pair[1]) {
            origins.sort_unstable();
            origins.dedup();
        }
        origins
    }

    pub(crate) fn has_projected_paths(
        group: &terminal_psi::DeclaredResultLifetime<terminal_psi::LifetimeMember>,
    ) -> bool {
        group.results.iter().any(|path| !path.is_empty())
            || group.inputs.iter().any(|input| {
                matches!(input,
                terminal_psi::BoundaryLifetimeDependency::Stored { path, .. } if !path.is_empty())
            })
    }

    pub fn parameter_index(&self) -> Option<u32> {
        match self.origin {
            PackageReviewBorrowOrigin::Parameter { index } => Some(index),
            PackageReviewBorrowOrigin::Invocation { .. }
            | PackageReviewBorrowOrigin::Projected(_) => None,
        }
    }

    pub fn invocation_carrier(&self) -> Option<&PackageReviewTypeIdentity> {
        match &self.origin {
            PackageReviewBorrowOrigin::Invocation { carrier } => Some(carrier),
            PackageReviewBorrowOrigin::Parameter { .. }
            | PackageReviewBorrowOrigin::Projected(_) => None,
        }
    }
}

impl PackageReviewParameterQualification {
    pub const fn structural_index(&self) -> u32 {
        self.structural_index
    }

    pub const fn domain(&self) -> &PackageReviewNominalIdentity {
        &self.domain
    }
}
