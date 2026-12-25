// Exact service-schema terminal permissions (`PackagePolicyTerminalPermissions`)
// for a package and target profile. Each `PackagePolicyTerminalService` retains
// the complete declared method schema in original declaration order alongside
// its sorted `permissions` subset, and `validate_canonical_structure` verifies
// that every permission targets a declared method and that generic service
// telescopes stay attached (`generics::validate`).

// These records capture review policy only — not exercised runtime authority or
// package admission.

use crate::record::PackageReviewServiceIdentity;
mod generics;

use super::{PackagePolicyServiceMethod, provider_policy::validate_service_methods};
use crate::record::accessors::field_projection_accessors;
use crate::record::validation::ordered_by;
use crate::record::{PackagePolicyTypeParameter, PackageReviewNominalIdentity};
use semantic_vocabulary::PackageKeyIdentity;
use semantic_vocabulary::TerminalAuthorityDisposition;
use target::TargetProfile;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyTerminalPermissions {
    pub package: PackageKeyIdentity,
    pub target: TargetProfile,
    pub services: Vec<PackagePolicyTerminalService>,
}

impl PackagePolicyTerminalPermissions {
    field_projection_accessors!(copied package: semantic_vocabulary::PackageKeyIdentity);
    field_projection_accessors!(copied target: target::TargetProfile);
    field_projection_accessors!(sliced services: &[PackagePolicyTerminalService]);

    pub(crate) fn validate_canonical_structure(&self) -> Result<(), &'static str> {
        ordered_by(&self.services, |left, right| {
            left.service.cmp(&right.service)
        })?;
        for service in &self.services {
            service.service.validate_resolved()?;
            let methods_strictly_ascending = validate_service_methods(
                &service.methods,
                &service.service.declaration,
                self.target,
            )?;
            generics::validate(service)?;
            if service.permissions.is_empty() {
                return Err("terminal permission service has no permissions");
            }
            ordered_by(&service.permissions, |left, right| {
                left.requirement.cmp(&right.requirement)
            })?;
            // Match sorted `permissions` against `methods` without quadratic scans:
            // when `methods` arrived in ascending requirement order we either do a
            // linear merge (when permissions cover at least 25% of methods) or
            // cursor-advanced binary search; when `methods` is unsorted, >16 methods
            // sort a temporary reference slice while smaller schemas scan linearly.
            if methods_strictly_ascending {
                let mut method_cursor = 0usize;
                let linear_merge =
                    service.methods.len() <= service.permissions.len().saturating_mul(4);
                for permission in &service.permissions {
                    if permission.requirement.validate_resolved().is_err() {
                        return Err(
                            "terminal permission is detached from its complete service schema",
                        );
                    }
                    if linear_merge {
                        while method_cursor < service.methods.len()
                            && service.methods[method_cursor].requirement < permission.requirement
                        {
                            method_cursor += 1;
                        }
                        if method_cursor >= service.methods.len()
                            || service.methods[method_cursor].requirement != permission.requirement
                        {
                            return Err(
                                "terminal permission is detached from its complete service schema",
                            );
                        }
                        method_cursor += 1;
                    } else {
                        let Some(offset) =
                            lookup_sorted_by(&service.methods[method_cursor..], |method| {
                                method.requirement.cmp(&permission.requirement)
                            })
                        else {
                            return Err(
                                "terminal permission is detached from its complete service schema",
                            );
                        };
                        method_cursor += offset + 1;
                    }
                }
            } else if service.methods.len() > 16 {
                let mut sorted_requirements: Vec<&PackageReviewNominalIdentity> = service
                    .methods
                    .iter()
                    .map(|method| &method.requirement)
                    .collect();
                sorted_requirements.sort_unstable();
                let mut requirement_cursor = 0usize;
                for permission in &service.permissions {
                    if permission.requirement.validate_resolved().is_err() {
                        return Err(
                            "terminal permission is detached from its complete service schema",
                        );
                    }
                    let Some(offset) = lookup_sorted(
                        &sorted_requirements[requirement_cursor..],
                        &&permission.requirement,
                    ) else {
                        return Err(
                            "terminal permission is detached from its complete service schema",
                        );
                    };
                    requirement_cursor += offset + 1;
                }
            } else {
                for permission in &service.permissions {
                    if permission.requirement.validate_resolved().is_err()
                        || !service
                            .methods
                            .iter()
                            .any(|method| method.requirement == permission.requirement)
                    {
                        return Err(
                            "terminal permission is detached from its complete service schema",
                        );
                    }
                }
            }
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyTerminalService {
    pub service: PackageReviewServiceIdentity,
    pub static_parameters: Vec<PackagePolicyTypeParameter>,
    pub lifetime_parameter_count: u32,
    pub methods: Vec<PackagePolicyServiceMethod>, // Complete schema in original declaration order, including unpermitted methods.
    pub permissions: Vec<PackagePolicyTerminalPermission>, // Non-empty, strictly sorted by `requirement`; every entry must exist in `methods`.
}

impl PackagePolicyTerminalService {
    field_projection_accessors!(sliced static_parameters: &[PackagePolicyTypeParameter]);
    field_projection_accessors!(borrowed service: &PackageReviewServiceIdentity);

    field_projection_accessors!(copied lifetime_parameter_count: u32);
    field_projection_accessors!(sliced methods: &[PackagePolicyServiceMethod]);
    field_projection_accessors!(sliced permissions: &[PackagePolicyTerminalPermission]);
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyTerminalPermission {
    pub requirement: PackageReviewNominalIdentity,
    pub permitted: TerminalAuthorityDisposition,
}

impl PackagePolicyTerminalPermission {
    field_projection_accessors!(borrowed requirement: &PackageReviewNominalIdentity);
    field_projection_accessors!(borrowed permitted: &TerminalAuthorityDisposition);
}

fn lookup_sorted<T: Ord>(slice: &[T], target: &T) -> Option<usize> {
    let first = slice.first()?;
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match slice[last_index].cmp(target) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search(target)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

// :EndpointFirstBinarySearch
// @Copypasta: duplicated from `boundary_policy/validation.rs`.
fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = slice.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search_by(compare)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}
