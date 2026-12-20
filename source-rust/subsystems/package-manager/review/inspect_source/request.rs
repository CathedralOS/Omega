// Adapter and locator parsing (`SourceAdapter` and `PackageSourceRequest`) for read-only package-source inspection.

use build_consent::source_acquisition::{GitSourceRequest, GitSourceRequestError};
use std::path::PathBuf;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SourceAdapter {
    Local,
    Git,
}

impl SourceAdapter {
    pub fn parse(value: &str) -> Result<Self, PackageSourceRequestParseError> {
        match value {
            "local" => Ok(Self::Local),
            "git" => Ok(Self::Git),
            _ => Err(PackageSourceRequestParseError::UnsupportedSourceAdapter {
                adapter: value.to_owned(),
            }),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackageSourceRequest {
    LocalPath(PathBuf),
    Git(GitSourceRequest),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackageSourceRequestParseError {
    UnsupportedSourceAdapter { adapter: String },
    EmptySourceLocator,
    LocalSourceCannotUseRevision { locator: String, rev: String },
    UnsupportedFileUrl { locator: String },
    InvalidGitRequest(GitSourceRequestError),
}

impl std::fmt::Display for PackageSourceRequestParseError {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnsupportedSourceAdapter { adapter } => {
                write!(output, "expected `local` or `git`, got `{adapter}`")
            }
            Self::EmptySourceLocator => output.write_str("source locator must not be empty"),
            Self::LocalSourceCannotUseRevision { .. } => {
                output.write_str("--rev applies only to --kind git")
            }
            Self::UnsupportedFileUrl { .. } => {
                output.write_str("expected an absolute file URL such as file:///path")
            }
            Self::InvalidGitRequest(error) => write!(output, "{error}"),
        }
    }
}

impl PackageSourceRequest {
    pub fn parse(
        adapter: SourceAdapter,
        locator: impl Into<String>,
        rev: Option<String>,
    ) -> Result<Self, PackageSourceRequestParseError> {
        let locator = locator.into();
        if locator.trim().is_empty() {
            return Err(PackageSourceRequestParseError::EmptySourceLocator);
        }
        match adapter {
            SourceAdapter::Local => {
                let parsed_url = file_url_path(&locator)?;
                reject_local_rev(&locator, &rev)?;
                let path = parsed_url.unwrap_or_else(|| PathBuf::from(locator));
                Ok(Self::LocalPath(path))
            }
            SourceAdapter::Git => GitSourceRequest::new(locator, rev)
                .map(Self::Git)
                .map_err(PackageSourceRequestParseError::InvalidGitRequest),
        }
    }
}

// Only absolute `file:///...` URLs are accepted; relative or host-qualified `file://` URLs are rejected.
fn file_url_path(locator: &str) -> Result<Option<PathBuf>, PackageSourceRequestParseError> {
    let Some(rest) = locator.strip_prefix("file://") else {
        return Ok(None);
    };
    if !rest.starts_with('/') {
        return Err(PackageSourceRequestParseError::UnsupportedFileUrl {
            locator: locator.to_owned(),
        });
    }
    Ok(Some(PathBuf::from(rest)))
}

fn reject_local_rev(
    locator: &str,
    rev: &Option<String>,
) -> Result<(), PackageSourceRequestParseError> {
    if let Some(rev) = rev {
        return Err(
            PackageSourceRequestParseError::LocalSourceCannotUseRevision {
                locator: locator.to_owned(),
                rev: rev.clone(),
            },
        );
    }
    Ok(())
}
