// Validates requester-local dependency alias uniqueness within a single purpose scope.

use super::ProjectedDependencies;
use crate::declarations::{AliasName, PackageName};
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

// Checks the back and front of `seen` before binary search so ascending inputs append in O(1).
fn lookup_sorted_alias(seen: &[(&str, usize)], alias: &str) -> Result<usize, usize> {
    let Some(&(last_alias, _)) = seen.last() else {
        return Err(0);
    };
    let last_index = seen.len() - 1;
    match last_alias.cmp(alias) {
        std::cmp::Ordering::Less => return Err(seen.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match seen[0].0.cmp(alias) {
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Less => {}
    }
    if last_index == 1 {
        return Err(1);
    }
    match seen[1..last_index].binary_search_by(|(existing, _)| (*existing).cmp(alias)) {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

// Avoids allocating a tracking table for 0–2 dependencies or already-ascending alias lists,
// materializing a sorted flat vector only when an out-of-order alias appears.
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

    let mut seen_unsorted: Option<Vec<(&str, usize)>> = None;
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
            match lookup_sorted_alias(seen, alias_str) {
                Ok(found_index) => {
                    return Err(DependencyAliasError::DuplicateAlias {
                        alias: dependency.source.resolved_alias(package_name),
                        first_occurrence: seen[found_index].1,
                        conflicting_occurrence: occurrence,
                    });
                }
                Err(insert_at) => seen.insert(insert_at, (alias_str, occurrence)),
            }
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
                    // Prior entries were strictly ascending, so extending directly
                    // produces a strictly sorted flat table without re-sorting.
                    let mut seen = Vec::with_capacity(authored_dependencies.len());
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
                        seen.push((prior_alias, prior_occurrence));
                    }
                    match lookup_sorted_alias(&seen, alias_str) {
                        Ok(found_index) => {
                            return Err(DependencyAliasError::DuplicateAlias {
                                alias: dependency.source.resolved_alias(package_name),
                                first_occurrence: seen[found_index].1,
                                conflicting_occurrence: occurrence,
                            });
                        }
                        Err(insert_at) => seen.insert(insert_at, (alias_str, occurrence)),
                    }
                    seen_unsorted = Some(seen);
                }
            }
        } else {
            previous_alias = Some((alias_str, occurrence));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declarations::dependencies::read::DependencySourceRequest;

    fn projected(explicit_aliases: &[Option<&str>]) -> ProjectedDependencies {
        explicit_aliases
            .iter()
            .enumerate()
            .map(|(index, alias)| DependencySourceRequest::Path {
                explicit_alias: alias.map(|name| AliasName::parse(name).unwrap()),
                location: format!("../dep_{index}"),
            })
            .collect::<Vec<_>>()
            .into()
    }

    #[test]
    fn validates_ascending_and_out_of_order_unique_aliases_and_reports_exact_duplicates() {
        let deps = projected(&[None, Some("zeta"), None, Some("alpha")]);
        let names: Vec<PackageName> = ["beta", "ignored", "gamma", "ignored"]
            .into_iter()
            .map(|name| PackageName::parse(name).unwrap())
            .collect();
        validate_alias_uniqueness(&deps, &names).unwrap();

        let dup_deps = projected(&[None, Some("zeta"), Some("alpha"), None]);
        let dup_names: Vec<PackageName> = ["beta", "ignored", "ignored", "beta"]
            .into_iter()
            .map(|name| PackageName::parse(name).unwrap())
            .collect();
        let error = validate_alias_uniqueness(&dup_deps, &dup_names).unwrap_err();
        assert_eq!(
            error,
            DependencyAliasError::DuplicateAlias {
                alias: AliasName::parse("beta").unwrap(),
                first_occurrence: 0,
                conflicting_occurrence: 3,
            }
        );
    }
}
