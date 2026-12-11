// Requester-local dependency alias uniqueness validation across a single purpose scope.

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

    let mut aliases: Vec<(&str, usize)> = Vec::with_capacity(authored_dependencies.len());
    for (occurrence, (dependency, package_name)) in authored_dependencies
        .iter()
        .zip(selected_package_names)
        .enumerate()
    {
        let alias_str = dependency
            .source
            .explicit_alias()
            .map_or_else(|| package_name.as_str(), AliasName::as_str);
        match aliases.binary_search_by(|(existing, _)| (*existing).cmp(alias_str)) {
            Ok(pos) => {
                return Err(DependencyAliasError::DuplicateAlias {
                    alias: dependency.source.resolved_alias(package_name),
                    first_occurrence: aliases[pos].1,
                    conflicting_occurrence: occurrence,
                });
            }
            Err(insert_pos) => aliases.insert(insert_pos, (alias_str, occurrence)),
        }
    }
    Ok(())
}
