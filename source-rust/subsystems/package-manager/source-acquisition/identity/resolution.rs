/*
Immutable source resolutions (`ImmutableSourceResolution`) and typed Git object
identifiers (`GitCommitId`, `GitTreeId`, `GitObjectIdAlgorithm`).

`ImmutableSourceResolution::git_recovery_owned_bytes` computes the exact
payload/capacity allowance for `ImmutableSourceResolution::git`'s tree hex
temporary and fixed-capacity domain-separated content-evidence buffer.
`derive_git_tree_content` bounds its evidence buffer by the largest supported
Git object ID (one format tag plus at most 64 lowercase hexadecimal bytes).
*/

use super::{IdentityError, SourceContentDigest, SourceLineage, decode_hex, encode_hex};

const GIT_TREE_CONTENT_EVIDENCE_DOMAIN: &[u8] = b"omega-git-tree-content-v1";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum SourceLineageFamily {
    Git,
    Bundled,
    Workspace,
    ExternalLocal,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ImmutableSourceResolution {
    Git {
        commit: GitCommitId,
        tree: GitTreeId,
        content: SourceContentDigest,
    },
    Bundled {
        content: SourceContentDigest,
    },
    Workspace {
        content: SourceContentDigest,
    },
    ExternalLocal {
        content: SourceContentDigest,
    },
}

impl ImmutableSourceResolution {
    #[doc(hidden)]
    pub fn git_recovery_owned_bytes(tree: &GitTreeId) -> usize {
        let hexadecimal = match tree.algorithm() {
            GitObjectIdAlgorithm::Sha1 => 40,
            GitObjectIdAlgorithm::Sha256 => 64,
        };
        hexadecimal + GIT_TREE_CONTENT_EVIDENCE_DOMAIN.len() + 1 + 64
    }

    pub fn git(commit: GitCommitId, tree: GitTreeId) -> Result<Self, IdentityError> {
        if commit.algorithm() != tree.algorithm() {
            return Err(IdentityError::GitObjectFormatMismatch);
        }
        let content = derive_git_tree_content(&tree);
        Ok(Self::Git {
            commit,
            tree,
            content,
        })
    }

    pub fn workspace(content: SourceContentDigest) -> Self {
        Self::Workspace { content }
    }

    pub fn external_local(content: SourceContentDigest) -> Self {
        Self::ExternalLocal { content }
    }

    /// A path-independent commitment to the complete resolution, including the
    /// selected Git revision when two commits name the same tree.
    pub fn identity_digest(&self) -> [u8; 32] {
        let mut digest = crate::source_acquisition::digest_encoder::DomainDigestEncoder::new(
            b"omega-immutable-source-resolution-v1\0",
        );
        match self {
            Self::Git { commit, tree, .. } => {
                digest.byte(0);
                digest.bytes(commit.0.bytes());
                digest.bytes(tree.0.bytes());
            }
            Self::Bundled { .. } => digest.byte(3),
            Self::Workspace { .. } => digest.byte(1),
            Self::ExternalLocal { .. } => digest.byte(2),
        }
        digest.raw(self.content().digest());
        digest.finish()
    }

    pub fn content(&self) -> &SourceContentDigest {
        match self {
            Self::Git { content, .. }
            | Self::Bundled { content }
            | Self::Workspace { content }
            | Self::ExternalLocal { content } => content,
        }
    }

    #[doc(hidden)]
    pub fn matches_lineage(&self, lineage: &SourceLineage) -> bool {
        matches!(
            (self, lineage.family()),
            (Self::Git { .. }, SourceLineageFamily::Git)
                | (Self::Bundled { .. }, SourceLineageFamily::Bundled)
                | (Self::Workspace { .. }, SourceLineageFamily::Workspace)
                | (
                    Self::ExternalLocal { .. },
                    SourceLineageFamily::ExternalLocal
                )
        )
    }
}

fn derive_git_tree_content(tree: &GitTreeId) -> SourceContentDigest {
    let tree_hex = tree.to_hex();
    let mut evidence = Vec::with_capacity(GIT_TREE_CONTENT_EVIDENCE_DOMAIN.len() + 1 + 64);
    evidence.extend_from_slice(GIT_TREE_CONTENT_EVIDENCE_DOMAIN);
    evidence.push(match tree.algorithm() {
        GitObjectIdAlgorithm::Sha1 => 1,
        GitObjectIdAlgorithm::Sha256 => 2,
    });
    evidence.extend_from_slice(tree_hex.as_bytes());
    SourceContentDigest::derive(&evidence)
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GitCommitId(GitObjectId);

impl GitCommitId {
    pub fn parse_hex(value: &str) -> Result<Self, IdentityError> {
        GitObjectId::parse_hex(value).map(Self)
    }

    pub fn algorithm(&self) -> GitObjectIdAlgorithm {
        self.0.algorithm()
    }

    pub fn to_hex(&self) -> String {
        self.0.to_hex()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GitTreeId(GitObjectId);

impl GitTreeId {
    pub fn parse_hex(value: &str) -> Result<Self, IdentityError> {
        GitObjectId::parse_hex(value).map(Self)
    }

    pub fn algorithm(&self) -> GitObjectIdAlgorithm {
        self.0.algorithm()
    }

    pub fn to_hex(&self) -> String {
        self.0.to_hex()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GitObjectIdAlgorithm {
    Sha1,
    Sha256,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum GitObjectId {
    Sha1([u8; 20]),
    Sha256([u8; 32]),
}

impl GitObjectId {
    fn parse_hex(value: &str) -> Result<Self, IdentityError> {
        match value.len() {
            40 => decode_hex(value)
                .and_then(|bytes| bytes.try_into().ok())
                .map(Self::Sha1)
                .ok_or(IdentityError::InvalidGitObjectId),
            64 => decode_hex(value)
                .and_then(|bytes| bytes.try_into().ok())
                .map(Self::Sha256)
                .ok_or(IdentityError::InvalidGitObjectId),
            _ => Err(IdentityError::InvalidGitObjectId),
        }
    }

    fn bytes(&self) -> &[u8] {
        match self {
            Self::Sha1(bytes) => bytes,
            Self::Sha256(bytes) => bytes,
        }
    }

    fn algorithm(&self) -> GitObjectIdAlgorithm {
        match self {
            Self::Sha1(_) => GitObjectIdAlgorithm::Sha1,
            Self::Sha256(_) => GitObjectIdAlgorithm::Sha256,
        }
    }

    fn to_hex(&self) -> String {
        match self {
            Self::Sha1(bytes) => encode_hex(bytes),
            Self::Sha256(bytes) => encode_hex(bytes),
        }
    }
}
