// Evaluated work requests (`ArtifactOnly`, `Dependency`) and validated
// successor entry paths emitted by a Build before resolution or settlement.

use crate::build_declarations::{DependencyPurpose, ProjectName};

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum BuildRequest {
    ArtifactOnly,
    Dependency {
        purpose: DependencyPurpose, // Keeps `Product` and `Build` dependency alias scopes separate.
        max_reach: semantic_vocabulary::dependency_reach::DependencyReach, // Upper bound on services the dependency may reach.
        alias: Option<ProjectName>, // `None` defaults to the target package's canonical name.
        source: BuildDependencySource,
    },
}

/// A successor chooses a file in the frozen source view by its package-relative filename.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct BuildEntryPath(Box<str>);

impl BuildEntryPath {
    pub fn validate(path: &str) -> Result<(), &'static str> {
        if build_consent::source_acquisition::selection::source_snapshot_path_is_canonical(
            path.as_bytes(),
            false,
        ) && path.rsplit('/').next().is_some_and(|file| {
            file.strip_suffix(".omg")
                .is_some_and(|stem| !stem.is_empty())
        }) {
            Ok(())
        } else {
            Err("Build successor entry must be a normalized package-relative `.omg` filename")
        }
    }

    pub fn parse(path: String) -> Result<Self, &'static str> {
        Self::validate(&path)?;
        Ok(Self(path.into_boxed_str()))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum BuildDependencySource {
    Path(Box<str>),
    Bundled(ProjectName),
    Git {
        repository: Box<str>,
        revision: Box<str>,
        package: Option<ProjectName>, // None selects the repository root; Some selects a named workspace member.
    },
}
