// Executed dependency ledgers and conservative source-edit parsing for `build.omg`.
//
// `DependencyProjections` splits direct dependency requests by their authorized context
// (`Product` vs. `Build`) so each scope retains its own requester-local ordering and alias
// validation without falling back to the other. `PackageSelection` records which package
// inside an acquired repository a Git request selects (`Root` when omitted), and
// `resolved_alias` derives the requester-local import name from either an explicit
// `|dependency|::with_alias` override or the dependency's own declared package name.

// Source-level parsing under `projection` exists solely to locate conservative edit windows
// and verify automated edits; it supplies no package-resolution authority. Actual
// dependencies come only from executed `BuildRequest`s via `from_executed_requests`.

mod aliases;
mod error;

mod policy;
#[path = "projection/projection.rs"]
mod projection;
mod source_literal;

pub(crate) use aliases::DependencyAliasError;
pub(crate) use error::DependencyProjectionError;
pub(crate) use policy::reject_authored_toolchain_vocabulary;

use crate::declarations::{AliasName, PackageName};
use aliases::validate_alias_uniqueness;
use package_compilation::build_declarations::BuildRequest;
pub use package_compilation::build_declarations::DependencyPurpose;
pub(crate) use projection::{
    EditableSource, extract_requests_from_source, project_source_for_edit,
};
use semantic_vocabulary::dependency_reach::DependencyReach;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum PackageSelection {
    Root,
    Named(PackageName),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum DependencySourceRequest {
    Bundled {
        explicit_alias: Option<AliasName>,
        name: PackageName,
    },
    Path {
        explicit_alias: Option<AliasName>,
        location: String,
    },
    Git {
        explicit_alias: Option<AliasName>,
        repository: String,
        revision: String,
        selection: PackageSelection,
    },
}

/// One ordered dependency registration within its requester's Build or Product scope.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DependencyUse {
    pub source: DependencySourceRequest,
    pub max_reach: DependencyReach,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ProjectedDependencies {
    authored_dependencies: Vec<DependencyUse>,
}

impl ProjectedDependencies {
    pub(crate) fn issued(authored_dependencies: Vec<DependencyUse>) -> Self {
        Self {
            authored_dependencies,
        }
    }

    pub(crate) fn authored_dependencies(&self) -> &[DependencyUse] {
        &self.authored_dependencies
    }

    pub(crate) fn validate_aliases(
        &self,
        selected_package_names: &[PackageName],
    ) -> Result<(), DependencyAliasError> {
        validate_alias_uniqueness(self, selected_package_names)
    }
}

impl From<Vec<DependencySourceRequest>> for ProjectedDependencies {
    fn from(authored_dependencies: Vec<DependencySourceRequest>) -> Self {
        Self::issued(
            authored_dependencies
                .into_iter()
                .map(|source| DependencyUse {
                    source,
                    max_reach: DependencyReach::default(),
                })
                .collect(),
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DependencyProjections {
    product: ProjectedDependencies, // Direct dependencies requested for the package's Product scope.
    build: ProjectedDependencies, // Direct dependencies requested for the package's Build scope; validated independently from `product`.
}

impl DependencyProjections {
    pub(crate) fn from_executed_requests<'request>(
        requests: impl IntoIterator<Item = &'request BuildRequest>,
    ) -> Result<Self, String> {
        use package_compilation::build_declarations::{BuildDependencySource, BuildRequest};
        let mut projected = Self::new(Vec::new().into(), Vec::new().into());
        for request in requests {
            let BuildRequest::Dependency {
                purpose,
                max_reach,
                alias,
                source,
            } = request
            else {
                continue;
            };
            let explicit_alias = alias
                .as_ref()
                .map(|name| AliasName::parse(name.as_str()))
                .transpose()?;
            let request = match source {
                BuildDependencySource::Bundled(name) => DependencySourceRequest::Bundled {
                    explicit_alias,
                    name: name.clone().into(),
                },
                BuildDependencySource::Path(location) => DependencySourceRequest::Path {
                    explicit_alias,
                    location: location.as_ref().to_owned(),
                },
                BuildDependencySource::Git {
                    repository,
                    revision,
                    package,
                } => DependencySourceRequest::Git {
                    explicit_alias,
                    repository: repository.as_ref().to_owned(),
                    revision: revision.as_ref().to_owned(),
                    selection: match package {
                        Some(name) => PackageSelection::Named(name.clone().into()),
                        None => PackageSelection::Root,
                    },
                },
            };
            let scope = match purpose {
                DependencyPurpose::Product => &mut projected.product,
                DependencyPurpose::Build => &mut projected.build,
            };
            scope.authored_dependencies.push(DependencyUse {
                source: request,
                max_reach: max_reach.clone(),
            });
        }
        Ok(projected)
    }

    pub fn new(product: ProjectedDependencies, build: ProjectedDependencies) -> Self {
        Self { product, build }
    }

    pub const fn product(&self) -> &ProjectedDependencies {
        &self.product
    }

    pub const fn build(&self) -> &ProjectedDependencies {
        &self.build
    }

    pub const fn projections(&self, purpose: DependencyPurpose) -> &ProjectedDependencies {
        match purpose {
            DependencyPurpose::Product => &self.product,
            DependencyPurpose::Build => &self.build,
        }
    }

    pub fn requests(&self, purpose: DependencyPurpose) -> &[DependencyUse] {
        self.projections(purpose).authored_dependencies()
    }

    pub(crate) fn authored_request_count(&self) -> usize {
        self.product.authored_dependencies().len() + self.build.authored_dependencies().len()
    }

    pub fn validate_aliases(
        &self,
        purpose: DependencyPurpose,
        selected_package_names: &[PackageName],
    ) -> Result<(), DependencyAliasError> {
        self.projections(purpose)
            .validate_aliases(selected_package_names)
    }
}

impl From<Vec<DependencySourceRequest>> for DependencyProjections {
    fn from(product_requests: Vec<DependencySourceRequest>) -> Self {
        Self::new(product_requests.into(), Vec::new().into())
    }
}

impl From<ProjectedDependencies> for DependencyProjections {
    fn from(product: ProjectedDependencies) -> Self {
        Self::new(product, Vec::new().into())
    }
}

impl DependencySourceRequest {
    pub(crate) fn build_request(
        &self,
        purpose: DependencyPurpose,
        max_reach: semantic_vocabulary::dependency_reach::DependencyReach,
    ) -> Result<BuildRequest, String> {
        use package_compilation::build_declarations::{
            BuildDependencySource, BuildRequest, ProjectName,
        };
        let alias = self
            .explicit_alias()
            .map(|name| ProjectName::parse(name.as_str()))
            .transpose()?;
        let source = match self {
            Self::Bundled { name, .. } => {
                BuildDependencySource::Bundled(ProjectName::parse(name.as_str())?)
            }
            Self::Path { location, .. } => {
                BuildDependencySource::Path(Box::from(location.as_str()))
            }
            Self::Git {
                repository,
                revision,
                selection,
                ..
            } => BuildDependencySource::Git {
                repository: Box::from(repository.as_str()),
                revision: Box::from(revision.as_str()),
                package: match selection {
                    PackageSelection::Root => None,
                    PackageSelection::Named(name) => Some(ProjectName::parse(name.as_str())?),
                },
            },
        };
        Ok(BuildRequest::Dependency {
            purpose,
            max_reach,
            alias,
            source,
        })
    }

    pub fn explicit_alias(&self) -> Option<&AliasName> {
        match self {
            Self::Path { explicit_alias, .. }
            | Self::Bundled { explicit_alias, .. }
            | Self::Git { explicit_alias, .. } => explicit_alias.as_ref(),
        }
    }

    pub fn resolved_alias(&self, package_name: &PackageName) -> AliasName {
        self.explicit_alias()
            .cloned()
            .unwrap_or_else(|| package_name.default_alias())
    }
}
