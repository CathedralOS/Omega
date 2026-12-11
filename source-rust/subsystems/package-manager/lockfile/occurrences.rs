// Occurrence coverage derived from the canonical source closure.
// Inside one closure the selected target and build execution profile are section-level facts, so occurrence identity reduces to `(package, purpose)`: the root occurs at `Product`, a `Product` edge propagates every purpose its requester holds, and a `Build` edge contributes `Build` for its selected package.

use crate::declarations::PackageKey;
use crate::declarations::dependencies::DependencyPurpose;
use crate::resolution::graph::CanonicalSourceClosureSubject;
use std::fmt;
use target::TargetProfile;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PackageCheckedContext {
    purpose: DependencyPurpose,
    target: TargetProfile,
    build_execution_profile: Option<TargetProfile>,
}

impl PackageCheckedContext {
    pub const fn new(
        purpose: DependencyPurpose,
        target: TargetProfile,
        build_execution_profile: Option<TargetProfile>,
    ) -> Self {
        Self {
            purpose,
            target,
            build_execution_profile,
        }
    }
    pub const fn purpose(self) -> DependencyPurpose {
        self.purpose
    }
    pub const fn target(self) -> TargetProfile {
        self.target
    }
    pub const fn build_execution_profile(self) -> Option<TargetProfile> {
        self.build_execution_profile
    }
}

const PRODUCT_ONLY: &[DependencyPurpose] = &[DependencyPurpose::Product];
const BUILD_ONLY: &[DependencyPurpose] = &[DependencyPurpose::Build];
const PRODUCT_AND_BUILD: &[DependencyPurpose] =
    &[DependencyPurpose::Product, DependencyPurpose::Build];

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackagePurposeCoverage {
    package: PackageKey,
    mask: u8, // non-zero bitmask of purposes this package occurrence set covers
}

impl PackagePurposeCoverage {
    pub const fn package(&self) -> &PackageKey {
        &self.package
    }

    pub const fn purposes(&self) -> &'static [DependencyPurpose] {
        match self.mask {
            1 => PRODUCT_ONLY,
            2 => BUILD_ONLY,
            3 => PRODUCT_AND_BUILD,
            _ => &[],
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackageOccurrenceRoster {
    coverages: Vec<PackagePurposeCoverage>, // coverages in the subject's canonical package order
}

impl PackageOccurrenceRoster {
    pub fn derive(
        source: &CanonicalSourceClosureSubject,
    ) -> Result<Self, PackageOccurrenceRosterError> {
        let packages = source.packages();
        let requests = source.dependency_requests();
        let mut purposes = Vec::new();
        crate::reserve!(purposes, packages.len(), PackageOccurrenceRosterError);
        purposes.resize(packages.len(), 0u8);
        let position = |key: &PackageKey| {
            packages
                .binary_search_by(|package| package.key().cmp(key))
                .map_err(|_| PackageOccurrenceRosterError::UnknownPackage)
        };
        let root = position(source.root().selected().key())?;
        purposes[root] = purpose_mask_bit(DependencyPurpose::Product);
        if !requests.is_empty() {
            let mut pending = Vec::new();
            crate::reserve!(pending, packages.len(), PackageOccurrenceRosterError);
            pending.push(root);
            while let Some(requester) = pending.pop() {
                let requester_key = packages[requester].key();
                let start = requests.partition_point(|request| request.requester() < requester_key);
                let end = start
                    + requests[start..]
                        .partition_point(|request| request.requester() == requester_key);
                for request in &requests[start..end] {
                    let contribution = if request.purpose().is_product() {
                        purposes[requester]
                    } else {
                        purpose_mask_bit(DependencyPurpose::Build)
                    };
                    let selected = position(request.selected().key())?;
                    if purposes[selected] & contribution != contribution {
                        purposes[selected] |= contribution;
                        pending.push(selected);
                    }
                }
            }
        }
        let mut coverages = Vec::new();
        crate::reserve!(coverages, packages.len(), PackageOccurrenceRosterError);
        for (package, &mask) in packages.iter().zip(purposes.iter()) {
            if mask == 0 {
                return Err(PackageOccurrenceRosterError::UnreachablePackage);
            }
            coverages.push(PackagePurposeCoverage {
                package: package.key().clone(),
                mask,
            });
        }
        Ok(Self { coverages })
    }

    pub(crate) fn coverages(&self) -> &[PackagePurposeCoverage] {
        &self.coverages
    }

    pub fn purposes(&self, package: &PackageKey) -> Option<&[DependencyPurpose]> {
        self.coverages
            .binary_search_by(|coverage| coverage.package.cmp(package))
            .ok()
            .map(|index| self.coverages[index].purposes())
    }

    pub(crate) fn is_occurrence(&self, package: &PackageKey, purpose: DependencyPurpose) -> bool {
        self.coverages
            .binary_search_by(|coverage| coverage.package.cmp(package))
            .ok()
            .is_some_and(|index| self.coverages[index].mask & purpose_mask_bit(purpose) != 0)
    }

    pub fn occurrence_count(&self) -> usize {
        self.coverages
            .iter()
            .map(|coverage| coverage.mask.count_ones() as usize)
            .sum()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PackageOccurrenceRosterError {
    UnknownPackage,
    UnreachablePackage,
    AllocationFailed,
}

impl fmt::Display for PackageOccurrenceRosterError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::UnknownPackage | Self::UnreachablePackage => {
                "source closure does not yield a complete occurrence roster"
            }
            Self::AllocationFailed => "package occurrence roster allocation failed",
        })
    }
}

impl std::error::Error for PackageOccurrenceRosterError {}

pub(crate) const fn purpose_mask_bit(purpose: DependencyPurpose) -> u8 {
    1u8 << purpose.canonical_tag()
}
