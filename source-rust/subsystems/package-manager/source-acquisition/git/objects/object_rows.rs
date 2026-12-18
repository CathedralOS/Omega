// In-memory tree entry rows and shared batch-slice payloads used across Git
// graph authentication and snapshot materialization.

use std::path::PathBuf;
use std::sync::{Arc, OnceLock};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct GitTreeEntry {
    pub(crate) relative_bytes: Vec<u8>, // Canonical slash-separated Git tree path bytes.
    pub(crate) relative_path: PathBuf,
    pub(crate) oid: String, // 40- or 64-hex Git object ID.
    pub(crate) size: u64,   // Declared byte length (`0` for `Tree` and `Gitlink`).
    pub(crate) kind: GitTreeEntryKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum GitTreeEntryKind {
    Tree,
    Gitlink, // Retained in the graph so parent tree hashes verify; rejected before blob transport or projection.
    File {
        executable: bool,
        bytes: GitBlobBytes,
    },
    Symlink {
        target_bytes: GitBlobBytes,
    },
}

impl GitTreeEntryKind {
    pub(crate) fn carries_blob(&self) -> bool {
        matches!(self, Self::File { .. } | Self::Symlink { .. })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct GitBlobBytes {
    pub(crate) batch: Arc<Vec<u8>>, // Shared `cat-file --batch` stdout buffer holding all fetched blobs.
    pub(crate) start: usize,        // Inclusive byte offset into `batch`.
    pub(crate) end: usize,          // Exclusive byte offset into `batch`.
}

impl GitBlobBytes {
    pub(crate) fn empty() -> Self {
        static EMPTY: OnceLock<Arc<Vec<u8>>> = OnceLock::new();
        Self {
            batch: Arc::clone(EMPTY.get_or_init(|| Arc::new(Vec::new()))),
            start: 0,
            end: 0,
        }
    }

    pub(crate) fn as_slice(&self) -> &[u8] {
        &self.batch[self.start..self.end]
    }
}

impl GitTreeEntry {
    pub(crate) fn validate_blob_entry(
        &self,
    ) -> Result<(), crate::source_acquisition::error::SourceResolveError> {
        if let GitTreeEntryKind::Gitlink = self.kind {
            return Err(
                crate::source_acquisition::error::SourceResolveError::GitSubmodulesUnsupported {
                    edges: vec![crate::source_acquisition::error::GitSubmoduleEdge {
                        path: self.relative_path.clone(),
                        commit: Some(self.oid.clone()),
                    }],
                },
            );
        }
        Ok(())
    }

    pub(crate) fn validate_source_entry(
        &self,
    ) -> Result<(), crate::source_acquisition::error::SourceResolveError> {
        self.validate_blob_entry()?;
        if self.relative_bytes.len() >= b".gitmodules".len()
            && self
                .relative_bytes
                .split(|byte| *byte == b'/')
                .any(|component| component.eq_ignore_ascii_case(b".gitmodules"))
        {
            return Err(
                crate::source_acquisition::error::SourceResolveError::GitSubmodulesUnsupported {
                    edges: vec![crate::source_acquisition::error::GitSubmoduleEdge {
                        path: self.relative_path.clone(),
                        commit: None,
                    }],
                },
            );
        }
        Ok(())
    }
}
