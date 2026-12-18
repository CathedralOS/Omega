// Validates Git source locators, revision selectors, and execution transports
// for `git` resolution requests.

#[cfg(any(test, feature = "test-fixtures"))]
use crate::source_acquisition::identity::digest::format_sha256;
use crate::source_acquisition::identity::{GitTransport, IdentityError, SourceLineage};
use crate::source_acquisition::limits::{GIT_LOCATOR_BYTE_LIMIT, GIT_REVISION_BYTE_LIMIT};
use std::fmt;
#[cfg(any(test, feature = "test-fixtures"))]
use std::path::Path;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GitSourceRequest {
    pub(crate) requested_locator: String, // Verbatim caller spelling preserved for lock provenance.
    pub(crate) fetch_locator: String, // Transport target; differs from `requested_locator` only in local test fixtures.
    pub(crate) locator_identity: String, // Canonical remote identity (GitHub/GitLab mapped to `https://.../.git`).
    pub(crate) requested_revision: String, // Closed selector (defaults to `"HEAD"`, no refspecs or leading `-`).
    pub(crate) lineage: SourceLineage,
    pub(crate) execution_transport: GitExecutionTransport,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum GitExecutionTransport {
    Https,
    Ssh,
    #[cfg(any(test, feature = "test-fixtures"))]
    File,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GitTransportProfile {
    Https,
    Ssh,
    TestFile,
}

impl GitTransportProfile {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Https => "https",
            Self::Ssh => "ssh",
            Self::TestFile => "test-file",
        }
    }
}

impl GitExecutionTransport {
    fn from_locator_transport(transport: GitTransport) -> Self {
        match transport {
            GitTransport::Https => Self::Https,
            GitTransport::SshUrl | GitTransport::ScpLike => Self::Ssh,
        }
    }

    pub(crate) fn cache_tag(self) -> &'static [u8] {
        match self {
            Self::Https => b"https",
            Self::Ssh => b"ssh",
            #[cfg(any(test, feature = "test-fixtures"))]
            Self::File => b"test-file",
        }
    }

    pub(crate) fn allowed_protocol(self) -> &'static str {
        match self {
            Self::Https | Self::Ssh => "https:ssh",
            #[cfg(any(test, feature = "test-fixtures"))]
            Self::File => "file",
        }
    }

    pub(crate) fn permits(self, transport: Self) -> bool {
        let permitted =
            matches!(self, Self::Https | Self::Ssh) && matches!(transport, Self::Https | Self::Ssh);
        #[cfg(any(test, feature = "test-fixtures"))]
        let permitted = permitted || matches!((self, transport), (Self::File, Self::File));
        permitted
    }

    pub(crate) fn profile(self) -> GitTransportProfile {
        match self {
            Self::Https => GitTransportProfile::Https,
            Self::Ssh => GitTransportProfile::Ssh,
            #[cfg(any(test, feature = "test-fixtures"))]
            Self::File => GitTransportProfile::TestFile,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GitSourceRequestError {
    EmptyLocator,
    LocatorTooLong { limit: usize },
    InvalidLocator(IdentityError),
    EmptyRevision,
    RevisionTooLong { limit: usize },
    InvalidRevision,
}

impl GitSourceRequest {
    // Preflights the heap allocation needed to construct a request during bounded
    // recovery: lineage copies plus `requested_locator`, `fetch_locator`, and up to
    // 24 bytes of canonical GitHub/GitLab prefix/suffix overhead.
    #[doc(hidden)]
    pub fn recovery_owned_bytes(locator: &str) -> Option<usize> {
        SourceLineage::git_recovery_owned_bytes(locator)?
            .checked_add(locator.len())?
            .checked_add(locator.len().checked_add(24)?)
    }

    pub fn new(
        locator: impl Into<String>,
        revision: Option<String>,
    ) -> Result<Self, GitSourceRequestError> {
        let locator = locator.into();
        if locator.is_empty() {
            return Err(GitSourceRequestError::EmptyLocator);
        }
        if locator.len() > GIT_LOCATOR_BYTE_LIMIT {
            return Err(GitSourceRequestError::LocatorTooLong {
                limit: GIT_LOCATOR_BYTE_LIMIT,
            });
        }
        if locator.trim() != locator {
            return Err(GitSourceRequestError::InvalidLocator(
                IdentityError::MalformedGitLocator,
            ));
        }
        let (lineage, locator_transport) = SourceLineage::git_with_transport(&locator)
            .map_err(GitSourceRequestError::InvalidLocator)?;
        let requested_revision = revision.unwrap_or_else(|| "HEAD".to_owned());
        validate_git_revision(&requested_revision)?;
        let locator_identity = canonical_git_locator(&lineage);
        Ok(Self {
            requested_locator: locator.clone(),
            fetch_locator: locator,
            locator_identity,
            requested_revision,
            lineage,
            execution_transport: GitExecutionTransport::from_locator_transport(locator_transport),
        })
    }

    pub fn locator_identity(&self) -> &str {
        &self.locator_identity
    }

    pub fn requested_locator(&self) -> &str {
        &self.requested_locator
    }

    pub fn requested_revision(&self) -> &str {
        &self.requested_revision
    }

    pub fn lineage(&self) -> &SourceLineage {
        &self.lineage
    }

    pub(crate) fn fetch_locator(&self) -> &str {
        &self.fetch_locator
    }

    pub(crate) fn execution_transport(&self) -> GitExecutionTransport {
        self.execution_transport
    }

    pub fn transport_profile(&self) -> GitTransportProfile {
        self.execution_transport.profile()
    }

    #[cfg(any(test, feature = "test-fixtures"))]
    #[doc(hidden)]
    pub(crate) fn for_local_test_repository(
        repository: &Path,
        revision: Option<String>,
        remote_locator: Option<&str>,
    ) -> Result<Self, GitSourceRequestError> {
        let remote_locator = match remote_locator {
            Some(locator) => locator.to_owned(),
            None => {
                let path_identity = crate::source_acquisition::digest_encoder::content_identity(
                    repository.as_os_str().to_string_lossy().as_bytes(),
                );
                format!(
                    "https://local-fixture.invalid/{}.git",
                    format_sha256(&path_identity)
                )
            }
        };
        let mut request = Self::new(remote_locator, revision)?;
        request.fetch_locator = local_test_fetch_locator(repository);
        request.execution_transport = GitExecutionTransport::File;
        Ok(request)
    }
}

// Git on Windows rejects verbatim `\\?\` prefixes in local fetch locators, so
// we strip them back to ordinary drive or UNC paths for test fixtures.
#[cfg(all(any(test, feature = "test-fixtures"), windows))]
fn local_test_fetch_locator(repository: &Path) -> String {
    let path = repository.display().to_string();
    if let Some(path) = path.strip_prefix(r"\\?\UNC\") {
        return format!(r"\\{path}");
    }
    path.strip_prefix(r"\\?\").unwrap_or(&path).to_owned()
}

#[cfg(all(any(test, feature = "test-fixtures"), not(windows)))]
fn local_test_fetch_locator(repository: &Path) -> String {
    repository.display().to_string()
}

impl fmt::Display for GitSourceRequestError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyLocator => formatter.write_str("Git source locator is empty"),
            Self::LocatorTooLong { limit } => {
                write!(formatter, "Git source locator exceeds {limit} bytes")
            }
            Self::InvalidLocator(error) => write!(formatter, "invalid Git source locator: {error}"),
            Self::EmptyRevision => formatter.write_str("Git source revision is empty"),
            Self::RevisionTooLong { limit } => {
                write!(formatter, "Git source revision exceeds {limit} bytes")
            }
            Self::InvalidRevision => formatter.write_str(
                "Git source revision must be one closed selector without refspec syntax",
            ),
        }
    }
}

impl std::error::Error for GitSourceRequestError {}

// Leading `-` is rejected to block Git option injection; `..`, `//`, and `.lock`
// segments are rejected so callers pass one closed revision rather than a refspec.
fn validate_git_revision(revision: &str) -> Result<(), GitSourceRequestError> {
    let bytes = revision.as_bytes();
    if bytes.is_empty() {
        return Err(GitSourceRequestError::EmptyRevision);
    }
    if bytes.len() > GIT_REVISION_BYTE_LIMIT {
        return Err(GitSourceRequestError::RevisionTooLong {
            limit: GIT_REVISION_BYTE_LIMIT,
        });
    }
    if matches!(bytes[0], b'-' | b'/' | b'.') || matches!(bytes[bytes.len() - 1], b'/' | b'.') {
        return Err(GitSourceRequestError::InvalidRevision);
    }
    let mut previous = 0_u8;
    for (index, &byte) in bytes.iter().enumerate() {
        if !(byte.is_ascii_alphanumeric() || matches!(byte, b'/' | b'.' | b'_' | b'-')) {
            return Err(GitSourceRequestError::InvalidRevision);
        }
        if byte == b'/' {
            if previous == b'/' || bytes[..index].ends_with(b".lock") {
                return Err(GitSourceRequestError::InvalidRevision);
            }
        } else if byte == b'.' && (previous == b'.' || previous == b'/') {
            return Err(GitSourceRequestError::InvalidRevision);
        }
        previous = byte;
    }
    if bytes.ends_with(b".lock") {
        return Err(GitSourceRequestError::InvalidRevision);
    }
    Ok(())
}

fn canonical_git_locator(lineage: &SourceLineage) -> String {
    fn join(parts: &[&str]) -> String {
        let mut result = String::with_capacity(parts.iter().map(|part| part.len()).sum());
        for part in parts {
            result.push_str(part);
        }
        result
    }
    match lineage {
        SourceLineage::GitHub(lineage) => join(&[
            "https://github.com/",
            lineage.owner(),
            "/",
            lineage.repository(),
            ".git",
        ]),
        SourceLineage::GitLab(lineage) => {
            join(&["https://gitlab.com/", lineage.repository_path(), ".git"])
        }
        SourceLineage::Git(lineage) => {
            let mut port_bytes = [0u8; 5];
            let mut start = port_bytes.len();
            if let Some(mut port) = lineage.port() {
                loop {
                    start -= 1;
                    port_bytes[start] = b'0' + u8::try_from(port % 10).expect("decimal digit");
                    port /= 10;
                    if port == 0 {
                        break;
                    }
                }
            }
            let (prefix, separator) = match lineage.transport() {
                GitTransport::Https => ("https://", "/"),
                GitTransport::SshUrl => ("ssh://", "/"),
                GitTransport::ScpLike => ("", ":"),
            };
            join(&[
                prefix,
                lineage.user().unwrap_or_default(),
                if lineage.user().is_some() { "@" } else { "" },
                lineage.host(),
                if lineage.port().is_some() { ":" } else { "" },
                std::str::from_utf8(&port_bytes[start..]).expect("decimal digits"),
                separator,
                lineage.repository_path(),
            ])
        }
        SourceLineage::Bundled { .. }
        | SourceLineage::Workspace(_)
        | SourceLineage::ExternalLocal(_) => {
            unreachable!("validated Git requests always carry Git lineage")
        }
    }
}
