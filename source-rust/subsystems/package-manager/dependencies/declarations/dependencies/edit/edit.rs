// Digest-bound, conservative edit plans for `build.omg` dependency declarations.
//
// Given a command-owned `build.omg` source string, `planning` projects its current
// dependency rows, locates an unconditional insertion or revision-literal span via `layout`,
// renders escaped Omega statements via `rendering`, and re-projects the edited source to
// verify the exact expected row sequence. Results classify as `Unchanged`,
// `Automatic(BuildFileReplacement)`, or `Manual(BuildDependencyManualPatch)`. Every
// proposed statement escapes caller-controlled strings as Omega literals so user input
// cannot inject syntax or comments.

// This module never reads or writes the filesystem and never attempts heuristic rewrites of
// noncanonical build signatures, inline closing-brace layouts, ambiguous matches, or
// preparing-Build rows; those cases fall back to `Manual` patch guidance. Even after an
// automatic edit is applied, executed Build discovery and Product review still validate the
// final meaning before publication.

mod layout;
mod planning;
mod rendering;

use crate::declarations::dependencies::read::DependencyProjectionError;
pub(crate) use planning::{plan_dependency_addition_from_source, plan_git_revision_from_source};
use rendering::source_digest;
use std::fmt;
use std::path::{Path, PathBuf};

use crate::declarations::editable_build::BUILD_MACHINE_NAME;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum BuildDependencyEditPlan {
    Unchanged,
    Automatic(BuildFileReplacement),
    Manual(BuildDependencyManualPatch),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct BuildFileReplacement {
    build_path: PathBuf,
    expected_sha256: [u8; 32], // Digest of the exact input source; callers must verify before writing.
    replacement_source: String,
}

impl BuildFileReplacement {
    pub(crate) fn from_sources(build_path: PathBuf, before: &str, proposed: String) -> Self {
        Self::new(build_path, source_digest(before), proposed)
    }

    fn new(build_path: PathBuf, expected_sha256: [u8; 32], replacement_source: String) -> Self {
        Self {
            build_path,
            expected_sha256,
            replacement_source,
        }
    }

    pub fn build_path(&self) -> &Path {
        &self.build_path
    }

    pub fn expected_sha256(&self) -> &[u8; 32] {
        &self.expected_sha256
    }

    pub(crate) fn replacement_source(&self) -> &str {
        &self.replacement_source
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct BuildDependencyManualPatch {
    build_path: PathBuf,
    expected_sha256: [u8; 32], // Digest of the input source this guidance was computed against.
    reason: BuildDependencyManualReason,
    current_statement: Option<String>,
    proposed_statement: String,
}

impl BuildDependencyManualPatch {
    fn new(
        build_path: PathBuf,
        expected_sha256: [u8; 32],
        reason: BuildDependencyManualReason,
        current_statement: Option<String>,
        proposed_statement: String,
    ) -> Self {
        Self {
            build_path,
            expected_sha256,
            reason,
            current_statement,
            proposed_statement,
        }
    }

    pub fn reason(&self) -> BuildDependencyManualReason {
        self.reason
    }

    pub(crate) fn proposed_statement(&self) -> &str {
        &self.proposed_statement
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum BuildDependencyEditError {
    ExpectedGitDependency,
    InvalidBuild(DependencyProjectionError),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BuildDependencyManualReason {
    AcceptedRequestMissing,
    AcceptedRequestAmbiguous,
    NonCanonicalBuildSignature,
    NonCanonicalBuildBodyLayout,
    CandidateAlreadyPresent,
    GeneratedEditRejected,
}

impl fmt::Display for BuildDependencyManualReason {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::NonCanonicalBuildSignature => {
                "dependency editing requires one mutable BuildPlan parameter on the free build machine"
            }
            Self::NonCanonicalBuildBodyLayout => {
                "the build entry closing brace has a noncanonical inline layout"
            }
            Self::AcceptedRequestMissing => {
                "the accepted dependency row is not present in the current build projection"
            }
            Self::AcceptedRequestAmbiguous => {
                "the accepted dependency row occurs more than once in the current build projection"
            }
            Self::CandidateAlreadyPresent => {
                "the candidate dependency row is already present separately from the accepted row"
            }
            Self::GeneratedEditRejected => {
                "the generated source did not project to the exact requested dependency rows"
            }
        })
    }
}

impl fmt::Display for BuildDependencyEditError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ExpectedGitDependency => {
                formatter.write_str("a targeted revision update requires a Git dependency")
            }
            Self::InvalidBuild(error) => {
                write!(formatter, "cannot edit invalid package build: {error}")
            }
        }
    }
}

impl std::error::Error for BuildDependencyEditError {}
