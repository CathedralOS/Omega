// Defines canonical `SourceLineage` variants and Git repository normalization
// for `identity`.

use super::locator::{
    CanonicalPort, ParsedGitLocator, is_github_owner, is_github_repository,
    validate_repository_path,
};
use super::resolution::SourceLineageFamily;
use super::{
    ExternalLocalLineage, IdentityError, WorkspaceMemberLineage, hash_field, hash_optional_field,
};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SourceLineage {
    GitHub(GitHubRepositoryLineage),
    GitLab(GitLabRepositoryLineage),
    Git(GenericGitLineage),
    Workspace(WorkspaceMemberLineage),
    Bundled {
        library: super::SourceContentDigest,
        directory: super::SourceRelativePath,
    },
    ExternalLocal(ExternalLocalLineage),
}

impl SourceLineage {
    // Preflights the owned heap bytes allocated while parsing `locator` into a
    // `SourceLineage`, including discarded parser strings: parsed user/host/port/path
    // fit within `locator`, GitHub/GitLab normalization copies the path at most once
    // more, and scheme normalization (or its error) adds at most `scheme.len()`.
    #[doc(hidden)]
    pub fn git_recovery_owned_bytes(locator: &str) -> Option<usize> {
        let scheme = locator
            .split_once("://")
            .map_or(0, |(scheme, _)| scheme.len());
        locator.len().checked_mul(2)?.checked_add(scheme)
    }

    pub fn git(locator: &str) -> Result<Self, IdentityError> {
        Self::git_with_transport(locator).map(|(lineage, _)| lineage)
    }

    pub(crate) fn git_with_transport(locator: &str) -> Result<(Self, GitTransport), IdentityError> {
        let parsed = ParsedGitLocator::parse(locator)?;
        let transport = parsed.transport;
        let lineage = if parsed.host.eq_ignore_ascii_case("github.com") {
            GitHubRepositoryLineage::from_parsed(parsed).map(Self::GitHub)
        } else if parsed.host.eq_ignore_ascii_case("gitlab.com") {
            GitLabRepositoryLineage::from_parsed(parsed).map(Self::GitLab)
        } else {
            GenericGitLineage::from_parsed(parsed).map(Self::Git)
        }?;
        Ok((lineage, transport))
    }

    pub(super) fn family(&self) -> SourceLineageFamily {
        match self {
            Self::GitHub(_) | Self::GitLab(_) | Self::Git(_) => SourceLineageFamily::Git,
            Self::Bundled { .. } => SourceLineageFamily::Bundled,
            Self::Workspace(_) => SourceLineageFamily::Workspace,
            Self::ExternalLocal(_) => SourceLineageFamily::ExternalLocal,
        }
    }

    // Feeds the lineage's canonical length-framed identity fields into a BLAKE3 hasher.
    #[doc(hidden)]
    pub fn hash_canonical(&self, hasher: &mut wire::crypto::blake3::Hasher) {
        match self {
            Self::GitHub(lineage) => {
                hash_field(hasher, b"github");
                hash_field(hasher, lineage.owner.as_bytes());
                hash_field(hasher, lineage.repository.as_bytes());
            }
            Self::GitLab(lineage) => {
                hash_field(hasher, b"gitlab");
                hash_field(hasher, lineage.repository_path.as_bytes());
            }
            Self::Git(lineage) => {
                hash_field(hasher, b"git");
                hash_field(hasher, lineage.transport.tag());
                hash_optional_field(hasher, lineage.user.as_deref().map(str::as_bytes));
                hash_field(hasher, lineage.host.as_bytes());
                hash_optional_field(hasher, lineage.port.as_ref().map(|port| port.as_bytes()));
                hash_field(hasher, lineage.repository_path.as_bytes());
            }
            Self::Bundled { library, directory } => {
                hash_field(hasher, b"bundled");
                hash_field(hasher, library.digest());
                hash_field(hasher, directory.as_str().as_bytes());
            }
            Self::Workspace(lineage) => {
                hash_field(hasher, b"workspace");
                hash_field(hasher, lineage.workspace_identity.as_bytes());
                hash_field(hasher, lineage.member_path.as_str().as_bytes());
            }
            Self::ExternalLocal(lineage) => {
                hash_field(hasher, b"external-local");
                hash_field(hasher, lineage.source_context.as_bytes());
                hash_field(hasher, lineage.canonical_path.as_bytes());
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GitHubRepositoryLineage {
    owner: String,      // ASCII-lowercased GitHub owner segment.
    repository: String, // ASCII-lowercased repository name with any trailing `.git` stripped.
}

impl GitHubRepositoryLineage {
    fn from_parsed(parsed: ParsedGitLocator<'_>) -> Result<Self, IdentityError> {
        if parsed.port.is_some() {
            return Err(IdentityError::PortNotAllowed);
        }
        match parsed.transport {
            GitTransport::Https => {
                if parsed.user.is_some() {
                    return Err(IdentityError::CredentialsNotAllowed);
                }
            }
            GitTransport::SshUrl | GitTransport::ScpLike => {
                if parsed.user != Some("git") {
                    return Err(IdentityError::UnexpectedGitHubSshUser);
                }
            }
        }

        let mut components = parsed.repository_path.split('/');
        let owner = components
            .next()
            .ok_or(IdentityError::MalformedRepositoryPath)?;
        let repository = components
            .next()
            .ok_or(IdentityError::MalformedRepositoryPath)?;
        if components.next().is_some() {
            return Err(IdentityError::MalformedRepositoryPath);
        }
        let repository = repository.strip_suffix(".git").unwrap_or(repository);
        if !is_github_owner(owner) || !is_github_repository(repository) {
            return Err(IdentityError::MalformedRepositoryPath);
        }

        Ok(Self {
            owner: owner.to_ascii_lowercase(),
            repository: repository.to_ascii_lowercase(),
        })
    }

    pub fn owner(&self) -> &str {
        &self.owner
    }

    pub fn repository(&self) -> &str {
        &self.repository
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GitLabRepositoryLineage {
    repository_path: String, // Case-preserved group/project path (at least one `/`) with trailing `.git` stripped.
}

impl GitLabRepositoryLineage {
    fn from_parsed(parsed: ParsedGitLocator<'_>) -> Result<Self, IdentityError> {
        if parsed.port.is_some() {
            return Err(IdentityError::PortNotAllowed);
        }
        match parsed.transport {
            GitTransport::Https => {
                if parsed.user.is_some() {
                    return Err(IdentityError::CredentialsNotAllowed);
                }
            }
            GitTransport::SshUrl | GitTransport::ScpLike => {
                if parsed.user != Some("git") {
                    return Err(IdentityError::UnexpectedGitLabSshUser);
                }
            }
        }

        let repository_path = match parsed.repository_path.strip_suffix(".git") {
            Some(stripped) => {
                validate_repository_path(stripped)?;
                stripped
            }
            None => parsed.repository_path,
        };
        if !repository_path.contains('/') {
            return Err(IdentityError::MalformedRepositoryPath);
        }
        Ok(Self {
            repository_path: repository_path.to_owned(),
        })
    }

    pub fn repository_path(&self) -> &str {
        &self.repository_path
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GenericGitLineage {
    transport: GitTransport,
    user: Option<String>,
    host: String, // ASCII-lowercased remote host.
    port: Option<CanonicalPort>,
    repository_path: String,
}

impl GenericGitLineage {
    fn from_parsed(parsed: ParsedGitLocator<'_>) -> Result<Self, IdentityError> {
        Ok(Self {
            transport: parsed.transport,
            user: parsed.user.map(str::to_owned),
            host: parsed.host.to_ascii_lowercase(),
            port: parsed.port,
            repository_path: parsed.repository_path.to_owned(),
        })
    }

    pub fn transport(&self) -> GitTransport {
        self.transport
    }

    pub fn user(&self) -> Option<&str> {
        self.user.as_deref()
    }

    pub fn host(&self) -> &str {
        &self.host
    }

    pub fn port(&self) -> Option<u16> {
        self.port.map(CanonicalPort::get)
    }

    pub fn repository_path(&self) -> &str {
        &self.repository_path
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GitTransport {
    Https,
    SshUrl,
    ScpLike,
}

impl GitTransport {
    fn tag(self) -> &'static [u8] {
        match self {
            Self::Https => b"https",
            Self::SshUrl => b"ssh-url",
            Self::ScpLike => b"scp-like",
        }
    }
}
