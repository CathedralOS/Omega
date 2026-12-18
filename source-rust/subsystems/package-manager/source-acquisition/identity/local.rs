// Workspace-member and external-local source lineages (`WorkspaceMemberLineage`,
// `SourceRelativePath`, `ExternalLocalLineage`) plus their domain-separated
// digests.

use super::{IdentityError, SourceLineage, decode_hex_fixed, encode_hex, hash_field};
use record_storage::{Record, RecordError, RecordReader, RecordWriter};
use std::path::{Component, Path, PathBuf};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WorkspaceMemberLineage {
    pub(super) workspace_identity: WorkspaceLineageIdentity, // Derived from the root source lineage; never recursive.
    pub(super) member_path: SourceRelativePath, // Normalized POSIX-style relative path under the workspace root.
}

impl WorkspaceMemberLineage {
    pub fn new(
        workspace_identity: WorkspaceLineageIdentity,
        member_path: SourceRelativePath,
    ) -> Self {
        Self {
            workspace_identity,
            member_path,
        }
    }

    pub fn workspace_identity(&self) -> &WorkspaceLineageIdentity {
        &self.workspace_identity
    }

    pub fn member_path(&self) -> &SourceRelativePath {
        &self.member_path
    }
}
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SourceRelativePath(String);

impl SourceRelativePath {
    pub fn parse(value: &str) -> Result<Self, IdentityError> {
        if value.is_empty()
            || value.starts_with('/')
            || value.ends_with('/')
            || value.split('/').any(|component| {
                component.is_empty()
                    || matches!(component, "." | "..")
                    || !component.bytes().all(is_portable_path_byte)
            })
        {
            return Err(IdentityError::InvalidSourceRelativePath);
        }
        Ok(Self(value.to_owned()))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

fn is_portable_path_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_' | b'.')
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExternalLocalLineage {
    pub(super) canonical_path: String, // Absolute, normalized, NUL-free UTF-8 host path.
    pub(super) source_context: ExternalSourceContext, // Binds host-local paths to their lock or review context.
}

impl Record for ExternalLocalLineage {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        self.source_context.digest().write(output)?;
        self.canonical_path.write(output)
    }

    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        let context = ExternalSourceContext(<[u8; 32]>::read(input)?);
        let path = String::read(input)?;
        input.allocate(
            Self::recovery_owned_bytes(&path)
                .ok_or_else(|| input.error("external-local path recovery allowance overflow"))?,
        )?;
        Self::from_canonical_path(path, context)
            .map_err(|_| input.error("invalid external-local package path"))
    }
}

impl ExternalLocalLineage {
    // Budgets lexical recovery's normalized `PathBuf` and possible error path
    // copy (2 bytes per input byte each for UTF-16 host paths, plus fixed error
    // text); the moved canonical UTF-8 input is charged by the caller.
    #[doc(hidden)]
    pub fn recovery_owned_bytes(path: &str) -> Option<usize> {
        path.len()
            .checked_mul(4)?
            .checked_add("recovered external source path was not absolute normalized UTF-8".len())
    }

    pub fn canonicalize(
        path: impl AsRef<Path>,
        source_context: ExternalSourceContext,
    ) -> Result<Self, IdentityError> {
        let canonical =
            std::fs::canonicalize(path.as_ref()).map_err(|error| IdentityError::CanonicalPath {
                path: path.as_ref().to_path_buf(),
                error: error.to_string(),
            })?;
        if !canonical.is_absolute()
            || canonical
                .components()
                .any(|component| matches!(component, Component::CurDir | Component::ParentDir))
        {
            return Err(IdentityError::CanonicalPath {
                path: canonical,
                error: "canonicalized path was not absolute and normalized".to_owned(),
            });
        }
        let canonical_path = canonical
            .to_str()
            .ok_or_else(|| IdentityError::UnsupportedNonUtf8Path(canonical.clone()))?
            .to_owned();

        Ok(Self {
            canonical_path,
            source_context,
        })
    }

    // Reconstructs an already-canonical path from storage or a review baseline
    // by checking lexical normalization without re-consulting the live filesystem.
    #[doc(hidden)]
    pub fn from_canonical_path(
        canonical_path: String,
        source_context: ExternalSourceContext,
    ) -> Result<Self, IdentityError> {
        let path = Path::new(&canonical_path);
        if canonical_path.as_bytes().contains(&0) || !path.is_absolute() {
            return Err(IdentityError::CanonicalPath {
                path: path.to_path_buf(),
                error: "recovered external source path was not absolute normalized UTF-8"
                    .to_owned(),
            });
        }
        let mut normalized = PathBuf::with_capacity(canonical_path.len());
        for component in path.components() {
            if matches!(component, Component::CurDir | Component::ParentDir) {
                return Err(IdentityError::CanonicalPath {
                    path: path.to_path_buf(),
                    error: "recovered external source path was not absolute normalized UTF-8"
                        .to_owned(),
                });
            }
            normalized.push(component);
        }
        if normalized.as_os_str() != path.as_os_str() {
            return Err(IdentityError::CanonicalPath {
                path: path.to_path_buf(),
                error: "recovered external source path was not absolute normalized UTF-8"
                    .to_owned(),
            });
        }
        Ok(Self {
            canonical_path,
            source_context,
        })
    }

    pub fn canonical_absolute_path(&self) -> &Path {
        Path::new(&self.canonical_path)
    }

    pub fn source_context(&self) -> &ExternalSourceContext {
        &self.source_context
    }
}

domain_digest!(WorkspaceLineageIdentity, b"omega-workspace-lineage-v1");
domain_digest!(ExternalSourceContext, b"omega-external-source-context-v1");
domain_digest!(SourceContentDigest, b"omega-source-content-v1");

impl WorkspaceLineageIdentity {
    pub(super) fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    pub fn from_root_source(root_source: &SourceLineage) -> Result<Self, IdentityError> {
        if matches!(root_source, SourceLineage::Workspace(_)) {
            return Err(IdentityError::RecursiveWorkspaceLineage);
        }
        let mut canonical = wire::crypto::blake3::Hasher::new();
        hash_field(&mut canonical, b"omega-source-lineage-canonical-v1");
        root_source.hash_canonical(&mut canonical);
        Ok(Self::derive(canonical.finalize().as_bytes()))
    }
}

impl ExternalSourceContext {
    pub(super) fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}
