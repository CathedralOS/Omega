// Requester-local dependency alias uniqueness validation across a single purpose scope.

use super::ProjectedDependencies;
use crate::declarations::{AliasName, PackageName};
use std::collections::HashMap;
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum DependencyAliasError {
    SelectedPackageCountMismatch {
        dependency_occurrences: usize,
        selected_packages: usize,
    },
    DuplicateAlias {
        alias: AliasName,
        first_occurrence: usize,
        conflicting_occurrence: usize,
    },
}

impl fmt::Display for DependencyAliasError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SelectedPackageCountMismatch {
                dependency_occurrences,
                selected_packages,
            } => write!(
                formatter,
                "cannot validate dependency aliases: {dependency_occurrences} dependency occurrences have {selected_packages} selected package declarations",
            ),
            Self::DuplicateAlias {
                alias,
                first_occurrence,
                conflicting_occurrence,
            } => write!(
                formatter,
                "dependency alias `{}` conflicts between occurrences {first_occurrence} and {conflicting_occurrence}",
                alias.as_str(),
            ),
        }
    }
}

impl std::error::Error for DependencyAliasError {}

pub(super) fn validate_alias_uniqueness(
    dependencies: &ProjectedDependencies,
    selected_package_names: &[PackageName],
) -> Result<(), DependencyAliasError> {
    let authored_dependencies = dependencies.authored_dependencies();
    if selected_package_names.len() != authored_dependencies.len() {
        return Err(DependencyAliasError::SelectedPackageCountMismatch {
            dependency_occurrences: authored_dependencies.len(),
            selected_packages: selected_package_names.len(),
        });
    }
    if authored_dependencies.len() <= 1 {
        return Ok(());
    }
    if authored_dependencies.len() == 2 {
        let first_alias = authored_dependencies[0]
            .source
            .explicit_alias()
            .map_or_else(|| selected_package_names[0].as_str(), AliasName::as_str);
        let second_alias = authored_dependencies[1]
            .source
            .explicit_alias()
            .map_or_else(|| selected_package_names[1].as_str(), AliasName::as_str);
        if first_alias == second_alias {
            return Err(DependencyAliasError::DuplicateAlias {
                alias: authored_dependencies[1]
                    .source
                    .resolved_alias(&selected_package_names[1]),
                first_occurrence: 0,
                conflicting_occurrence: 1,
            });
        }
        return Ok(());
    }

    let mut seen_unsorted: Option<HashMap<&str, usize>> = None;
    let mut previous_alias: Option<(&str, usize)> = None;
    for (occurrence, (dependency, package_name)) in authored_dependencies
        .iter()
        .zip(selected_package_names)
        .enumerate()
    {
        let alias_str = dependency
            .source
            .explicit_alias()
            .map_or_else(|| package_name.as_str(), AliasName::as_str);
        if let Some(seen) = &mut seen_unsorted {
            if let Some(&first_occurrence) = seen.get(alias_str) {
                return Err(DependencyAliasError::DuplicateAlias {
                    alias: dependency.source.resolved_alias(package_name),
                    first_occurrence,
                    conflicting_occurrence: occurrence,
                });
            }
            seen.insert(alias_str, occurrence);
        } else if let Some((previous, first_occurrence)) = previous_alias {
            match previous.cmp(alias_str) {
                std::cmp::Ordering::Less => previous_alias = Some((alias_str, occurrence)),
                std::cmp::Ordering::Equal => {
                    return Err(DependencyAliasError::DuplicateAlias {
                        alias: dependency.source.resolved_alias(package_name),
                        first_occurrence,
                        conflicting_occurrence: occurrence,
                    });
                }
                std::cmp::Ordering::Greater => {
                    let mut seen = HashMap::with_capacity(authored_dependencies.len());
                    for (prior_occurrence, (prior_dependency, prior_name)) in authored_dependencies
                        [..occurrence]
                        .iter()
                        .zip(&selected_package_names[..occurrence])
                        .enumerate()
                    {
                        let prior_alias = prior_dependency
                            .source
                            .explicit_alias()
                            .map_or_else(|| prior_name.as_str(), AliasName::as_str);
                        seen.insert(prior_alias, prior_occurrence);
                    }
                    if let Some(&prior_first) = seen.get(alias_str) {
                        return Err(DependencyAliasError::DuplicateAlias {
                            alias: dependency.source.resolved_alias(package_name),
                            first_occurrence: prior_first,
                            conflicting_occurrence: occurrence,
                        });
                    }
                    seen.insert(alias_str, occurrence);
                    seen_unsorted = Some(seen);
                }
            }
        } else {
            previous_alias = Some((alias_str, occurrence));
        }
    }
    Ok(())
}
