// We derive the canonical `(package, purpose)` occurrence roster from a source
// closure by propagating `Product` and `Build` reachability from the root.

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
// High bit of each `purposes` byte tracks worklist membership so fixed-point
// propagation needs no separate `visited` bitmap.
const IN_PENDING_MASK: u8 = 0x80;
// Sentinel for lazily cached target indices in `edge_targets` so repeated
// fixed-point visits avoid re-searching `packages`.
const UNRESOLVED_TARGET: u32 = u32::MAX;

pub(crate) const fn purposes_for_mask(mask: u8) -> &'static [DependencyPurpose] {
    match mask {
        1 => PRODUCT_ONLY,
        2 => BUILD_ONLY,
        3 => PRODUCT_AND_BUILD,
        _ => &[],
    }
}

pub(crate) fn derive_purpose_masks(
    source: &CanonicalSourceClosureSubject,
) -> Result<Vec<u8>, PackageOccurrenceRosterError> {
    let packages = source.packages();
    let requests = source.dependency_requests();
    if packages.len() >= UNRESOLVED_TARGET as usize || requests.len() > u32::MAX as usize {
        return Err(PackageOccurrenceRosterError::AllocationFailed);
    }
    let mut purposes = Vec::new();
    crate::reserve!(purposes, packages.len(), PackageOccurrenceRosterError);
    purposes.resize(packages.len(), 0u8);
    let position = |key: &PackageKey| -> Result<u32, PackageOccurrenceRosterError> {
        crate::resolution::graph::ResolvedSourceIdentity::index_in(packages, key)
            .map(|index| index as u32)
            .ok_or(PackageOccurrenceRosterError::UnknownPackage)
    };
    let root = position(source.root().selected().key())?;
    purposes[root as usize] = purpose_mask_bit(DependencyPurpose::Product);
    if !requests.is_empty() {
        // Both `packages` and `requests` are sorted by requester `PackageKey`;
        // build per-package edge ranges in one O(V + E) lockstep pass.
        let mut edge_ranges: Vec<(u32, u32)> = Vec::new();
        crate::reserve!(edge_ranges, packages.len(), PackageOccurrenceRosterError);
        let mut request_cursor = 0usize;
        for package in packages {
            let package_key = package.key();
            while request_cursor < requests.len()
                && requests[request_cursor].requester() < package_key
            {
                request_cursor += 1;
            }
            let start = request_cursor as u32;
            while request_cursor < requests.len()
                && requests[request_cursor].requester() == package_key
            {
                request_cursor += 1;
            }
            edge_ranges.push((start, request_cursor as u32));
        }

        let mut edge_targets: Vec<u32> = Vec::new();
        crate::reserve!(edge_targets, requests.len(), PackageOccurrenceRosterError);
        edge_targets.resize(requests.len(), UNRESOLVED_TARGET);

        let mut pending: Vec<u32> = Vec::new();
        crate::reserve!(pending, packages.len(), PackageOccurrenceRosterError);
        purposes[root as usize] |= IN_PENDING_MASK;
        pending.push(root);
        while let Some(requester_u32) = pending.pop() {
            let requester = requester_u32 as usize;
            purposes[requester] &= !IN_PENDING_MASK;
            let requester_mask = purposes[requester];
            let (start_u32, end_u32) = edge_ranges[requester];
            let start = start_u32 as usize;
            let end = end_u32 as usize;
            for (edge_index, request) in requests[start..end].iter().enumerate() {
                let global_edge_index = start + edge_index;
                let contribution = if request.purpose().is_product() {
                    requester_mask
                } else {
                    purpose_mask_bit(DependencyPurpose::Build)
                };
                let mut selected_u32 = edge_targets[global_edge_index];
                if selected_u32 == UNRESOLVED_TARGET {
                    selected_u32 = position(request.selected().key())?;
                    edge_targets[global_edge_index] = selected_u32;
                }
                let selected = selected_u32 as usize;
                if purposes[selected] & contribution != contribution {
                    purposes[selected] |= contribution;
                    if purposes[selected] & IN_PENDING_MASK == 0 {
                        purposes[selected] |= IN_PENDING_MASK;
                        pending.push(selected_u32);
                    }
                }
            }
        }
    }
    if purposes.contains(&0u8) {
        return Err(PackageOccurrenceRosterError::UnreachablePackage);
    }
    Ok(purposes)
}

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
        purposes_for_mask(self.mask)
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
        let purposes = derive_purpose_masks(source)?;
        let packages = source.packages();
        let mut coverages = Vec::new();
        crate::reserve!(coverages, packages.len(), PackageOccurrenceRosterError);
        for (package, mask) in packages.iter().zip(purposes) {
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

    fn lookup_coverage_index(&self, package: &PackageKey) -> Option<usize> {
        let first = self.coverages.first()?;
        match first.package.cmp(package) {
            std::cmp::Ordering::Equal => return Some(0),
            std::cmp::Ordering::Greater => return None,
            std::cmp::Ordering::Less => {}
        }
        let last_index = self.coverages.len() - 1;
        if last_index == 0 {
            return None;
        }
        match self.coverages[last_index].package.cmp(package) {
            std::cmp::Ordering::Equal => return Some(last_index),
            std::cmp::Ordering::Less => return None,
            std::cmp::Ordering::Greater => {}
        }
        if last_index == 1 {
            return None;
        }
        self.coverages[1..last_index]
            .binary_search_by(|coverage| coverage.package.cmp(package))
            .ok()
            .map(|offset| offset + 1)
    }

    pub fn purposes(&self, package: &PackageKey) -> Option<&[DependencyPurpose]> {
        self.lookup_coverage_index(package)
            .map(|index| self.coverages[index].purposes())
    }

    pub(crate) fn is_occurrence(&self, package: &PackageKey, purpose: DependencyPurpose) -> bool {
        self.lookup_coverage_index(package)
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
