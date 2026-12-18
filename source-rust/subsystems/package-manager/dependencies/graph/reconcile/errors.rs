// Defines traversal limits, custody conflict records, and resolution error types for source-closure reconciliation.

use super::DependencyRequestPath;
#[cfg(test)]
use crate::declarations::dependencies::read::DependencySourceRequest;
use crate::declarations::dependencies::read::{DependencyAliasError, DependencyPurpose};
use crate::declarations::{BuildDeclarationKind, PackageKey};
use crate::resolution::graph::{
    CanonicalSourceClosureSubjectLimits, PackageClosureValidationError,
};
use crate::resolution::source::PackageSourceCustody;
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackageSourceClosureConflictCandidate {
    pub(super) custody: PackageSourceCustody,
    pub(super) requesting_paths: Vec<DependencyRequestPath>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackageSourceClosureConflict {
    pub(super) key: PackageKey,
    pub(super) candidates: Vec<PackageSourceClosureConflictCandidate>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PackageSourceClosureLimits {
    pub max_packages: usize, // Ceiling on distinct accepted packages in the closure.
    pub max_dependency_requests: usize, // Ceiling on total dependency edges requested across all packages.
    pub max_depth: usize,               // Maximum root-to-package dependency hop depth.
}

impl Default for PackageSourceClosureLimits {
    fn default() -> Self {
        // A closure admitted during acquisition must fit the canonical subject.
        let subject = CanonicalSourceClosureSubjectLimits::default();
        Self {
            max_packages: subject.maximum_packages,
            max_dependency_requests: subject.maximum_dependency_requests,
            max_depth: 128,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PackageSourceClosureLimitKind {
    Packages,
    DependencyRequests,
    Depth,
}

#[derive(Debug)]
pub(crate) enum PackageSourceClosureResolutionError<E> {
    Adapter {
        requester: PackageKey,
        purpose: DependencyPurpose,
        dependency_index: usize,
        #[cfg(test)]
        request: DependencySourceRequest,
        error: E,
    },
    LimitExceeded {
        kind: PackageSourceClosureLimitKind,
        limit: usize,
    },
    ConflictingCustody {
        conflicts: Vec<PackageSourceClosureConflict>,
    },
    InvalidClosure {
        errors: Vec<PackageClosureValidationError>,
    },
    InvalidDependencyRole {
        requester: PackageKey,
        purpose: DependencyPurpose,
        dependency_index: usize,
        selected: PackageKey,
        role: BuildDeclarationKind,
    },
    InvalidAliases {
        requester: PackageKey,
        purpose: DependencyPurpose,
        error: DependencyAliasError,
    },
}

impl<E: fmt::Display> fmt::Display for PackageSourceClosureResolutionError<E> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Adapter {
                requester,
                purpose,
                dependency_index,
                error,
                ..
            } => write!(
                formatter,
                "source adapter failed for {purpose_name} dependency row {dependency_index} of package `{requester_name}`: {error}",
                purpose_name = purpose.name(),
                requester_name = requester.name().as_str(),
            ),
            Self::LimitExceeded { kind, limit } => write!(
                formatter,
                "package source closure exceeded its {kind:?} limit of {limit}"
            ),
            Self::ConflictingCustody { conflicts } => write!(
                formatter,
                "source closure contains conflicting custody for {} package key(s)",
                conflicts.len()
            ),
            Self::InvalidClosure { errors } => {
                write!(
                    formatter,
                    "resolved package source closure failed {} graph validation check(s)",
                    errors.len()
                )?;
                if let Some(cycle) = errors.iter().find_map(|error| {
                    if let PackageClosureValidationError::DependencyCycle { cycle } = error {
                        Some(cycle)
                    } else {
                        None
                    }
                }) {
                    formatter.write_str("; dependency cycle: ")?;
                    for (position, package) in cycle.iter().take(16).enumerate() {
                        if position != 0 {
                            formatter.write_str(" -> ")?;
                        }
                        formatter.write_str(package.name().as_str())?;
                    }
                    if cycle.len() > 16 {
                        formatter.write_str(" -> ...")?;
                    }
                }
                Ok(())
            }
            Self::InvalidDependencyRole {
                requester,
                purpose,
                dependency_index,
                selected,
                role,
            } => write!(
                formatter,
                "{} dependency row {dependency_index} of package `{}` selected `{}` with non-package role {role:?}",
                purpose.name(),
                requester.name().as_str(),
                selected.name().as_str(),
            ),
            Self::InvalidAliases {
                requester,
                purpose,
                error,
            } => write!(
                formatter,
                "{} dependencies of package `{}` have invalid aliases: {error}",
                purpose.name(),
                requester.name().as_str(),
            ),
        }
    }
}

impl<E: std::error::Error + 'static> std::error::Error for PackageSourceClosureResolutionError<E> {}
