// Strict Git locator parser (`ParsedGitLocator` and `CanonicalPort`) for the
// `identity` module, rejecting embedded credentials, queries/fragments, path
// traversal, and invalid host or repository characters.

use super::{GitTransport, IdentityError};
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

#[derive(Debug)]
pub(super) struct ParsedGitLocator<'a> {
    pub(super) transport: GitTransport,
    pub(super) user: Option<&'a str>,
    pub(super) host: &'a str,
    pub(super) port: Option<CanonicalPort>,
    pub(super) repository_path: &'a str,
}

impl<'a> ParsedGitLocator<'a> {
    pub(super) fn parse(locator: &'a str) -> Result<Self, IdentityError> {
        if locator
            .as_bytes()
            .iter()
            .any(|&byte| byte == b'?' || byte == b'#')
        {
            return Err(IdentityError::QueryOrFragmentNotAllowed);
        }

        if let Some((scheme, remainder)) = locator.split_once("://") {
            if scheme.eq_ignore_ascii_case("https") {
                return Self::parse_url(GitTransport::Https, remainder);
            }
            if scheme.eq_ignore_ascii_case("ssh") {
                return Self::parse_url(GitTransport::SshUrl, remainder);
            }
            return Err(IdentityError::UnsupportedGitProtocol {
                scheme: scheme.to_owned(),
            });
        }

        Self::parse_scp_like(locator)
    }

    fn parse_url(transport: GitTransport, remainder: &'a str) -> Result<Self, IdentityError> {
        let (authority, path) = remainder
            .split_once('/')
            .ok_or(IdentityError::MalformedGitLocator)?;
        if authority.is_empty() || path.is_empty() || path.starts_with('/') {
            return Err(IdentityError::MalformedGitLocator);
        }

        let (user, host_and_port) = match authority.rsplit_once('@') {
            Some((user_info, host)) => {
                if user_info.is_empty()
                    || user_info
                        .as_bytes()
                        .iter()
                        .any(|&byte| byte == b':' || byte == b'@')
                {
                    return Err(IdentityError::CredentialsNotAllowed);
                }
                if transport == GitTransport::Https {
                    return Err(IdentityError::CredentialsNotAllowed);
                }
                validate_ssh_user(user_info)?;
                (Some(user_info), host)
            }
            None => {
                if transport == GitTransport::SshUrl {
                    return Err(IdentityError::MalformedGitLocator);
                }
                (None, authority)
            }
        };
        let (host, port) = parse_host_and_port(host_and_port)?;
        validate_repository_path(path)?;

        Ok(Self {
            transport,
            user,
            host,
            port,
            repository_path: path,
        })
    }

    fn parse_scp_like(locator: &'a str) -> Result<Self, IdentityError> {
        let (user_and_host, path) = locator
            .split_once(':')
            .ok_or(IdentityError::MalformedGitLocator)?;
        let (user, host) = user_and_host
            .split_once('@')
            .ok_or(IdentityError::MalformedGitLocator)?;
        if user.is_empty() || host.is_empty() || user.contains(':') || host.contains('@') {
            return Err(IdentityError::MalformedGitLocator);
        }
        validate_ssh_user(user)?;
        validate_host(host)?;
        validate_repository_path(path)?;

        Ok(Self {
            transport: GitTransport::ScpLike,
            user: Some(user),
            host,
            port: None,
            repository_path: path,
        })
    }
}

#[derive(Debug, Clone, Copy)]
pub(super) struct CanonicalPort {
    value: u16,      // Non-zero TCP port in 1..=65535.
    digits: [u8; 5], // Canonical ASCII decimal digits without leading zeros.
    len: u8,         // Active prefix length in `digits` (1..=5).
}

impl CanonicalPort {
    fn parse(value: &str) -> Result<Self, IdentityError> {
        let bytes = value.as_bytes();
        if bytes.is_empty() || bytes.len() > 5 || bytes[0] == b'0' {
            return Err(IdentityError::MalformedGitLocator);
        }
        let mut parsed = 0u16;
        let mut digits = [0u8; 5];
        for (index, &byte) in bytes.iter().enumerate() {
            if !byte.is_ascii_digit() {
                return Err(IdentityError::MalformedGitLocator);
            }
            parsed = parsed
                .checked_mul(10)
                .and_then(|current| current.checked_add(u16::from(byte - b'0')))
                .ok_or(IdentityError::MalformedGitLocator)?;
            digits[index] = byte;
        }
        if parsed == 0 {
            return Err(IdentityError::MalformedGitLocator);
        }
        Ok(Self {
            value: parsed,
            digits,
            len: bytes.len() as u8,
        })
    }

    pub(super) const fn get(self) -> u16 {
        self.value
    }

    pub(super) fn as_bytes(&self) -> &[u8] {
        &self.digits[..usize::from(self.len)]
    }
}

impl PartialEq for CanonicalPort {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}

impl Eq for CanonicalPort {}

impl PartialOrd for CanonicalPort {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

// Order and hash by the canonical ASCII decimal digits so `CanonicalPort`
// matches textual port ordering without allocating formatting scratch.
impl Ord for CanonicalPort {
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_bytes().cmp(other.as_bytes())
    }
}

impl Hash for CanonicalPort {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let text = std::str::from_utf8(self.as_bytes()).expect("ASCII decimal port");
        text.hash(state);
    }
}

// Bracketed IPv6 literals are rejected; only DNS-style hostnames are accepted.
fn parse_host_and_port(value: &str) -> Result<(&str, Option<CanonicalPort>), IdentityError> {
    if value.starts_with('[') || value.contains(']') {
        return Err(IdentityError::MalformedGitLocator);
    }
    let (host, port) = match value.rsplit_once(':') {
        Some((host, port)) => {
            if host.contains(':') {
                return Err(IdentityError::MalformedGitLocator);
            }
            (host, Some(CanonicalPort::parse(port)?))
        }
        None => (value, None),
    };
    validate_host(host)?;
    Ok((host, port))
}

fn validate_host(value: &str) -> Result<(), IdentityError> {
    if value.is_empty()
        || value.starts_with('.')
        || value.ends_with('.')
        || value.split('.').any(|label| {
            label.is_empty()
                || label.starts_with('-')
                || label.ends_with('-')
                || !label
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-')
        })
    {
        return Err(IdentityError::MalformedGitLocator);
    }
    Ok(())
}

fn validate_ssh_user(value: &str) -> Result<(), IdentityError> {
    if value.is_empty()
        || !value
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_'))
    {
        return Err(IdentityError::MalformedGitLocator);
    }
    Ok(())
}

pub(super) fn validate_repository_path(value: &str) -> Result<(), IdentityError> {
    if value.is_empty() || value.starts_with('/') || value.ends_with('/') {
        return Err(IdentityError::MalformedRepositoryPath);
    }
    for component in value.split('/') {
        if component.is_empty()
            || matches!(component, "." | "..")
            || !component.bytes().all(is_repository_path_byte)
        {
            return Err(IdentityError::MalformedRepositoryPath);
        }
    }
    Ok(())
}

fn is_repository_path_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'-' | b'_')
}

pub(super) fn is_github_owner(value: &str) -> bool {
    !value.is_empty()
        && value.len() <= 39
        && !value.starts_with('-')
        && !value.ends_with('-')
        && value
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-')
}

pub(super) fn is_github_repository(value: &str) -> bool {
    !value.is_empty()
        && value.len() <= 100
        && !matches!(value, "." | "..")
        && value.bytes().all(is_repository_path_byte)
}
