// Defines package names, snake_case dependency aliases, and domain-separated `PackageKey` identities.

use build_consent::source_acquisition::SourceLineage;
use semantic_vocabulary::PackageKeyIdentity;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PackageName(String);

impl PackageName {
    pub fn parse(value: impl Into<String>) -> Result<Self, String> {
        let value = value.into();
        package_compilation::build_declarations::ProjectName::parse(value.clone())?;
        Ok(Self(value))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }

    pub(crate) fn default_alias(&self) -> AliasName {
        AliasName(self.0.clone())
    }
}

impl From<package_compilation::build_declarations::ProjectName> for PackageName {
    fn from(value: package_compilation::build_declarations::ProjectName) -> Self {
        Self(value.into_string())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct AliasName(String);

impl AliasName {
    pub(crate) fn is_valid(value: &str) -> bool {
        is_snake_case(value)
    }

    pub fn parse(value: impl Into<String>) -> Result<Self, String> {
        let value = value.into();
        if Self::is_valid(&value) {
            Ok(Self(value))
        } else {
            Err(format!(
                "dependency alias `{value}` must use snake_case Omega identifier spelling"
            ))
        }
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PackageKey {
    name: PackageName,
    source_lineage: SourceLineage,
    // Precomputed nonzero domain-separated BLAKE3 digest of `(name, source_lineage)`.
    // Both inputs are immutable, and requester/settlement walks query the same key
    // thousands of times before opening a Product.
    identity: PackageKeyIdentity,
}

impl PackageKey {
    pub fn new(name: PackageName, source_lineage: SourceLineage) -> Self {
        let mut hasher = wire::crypto::blake3::Hasher::new();
        hash_field(&mut hasher, b"omega-package-key-identity-v1");
        hash_field(&mut hasher, name.as_str().as_bytes());
        source_lineage.hash_canonical(&mut hasher);
        let identity = PackageKeyIdentity::from_digest(hasher.finalize().into())
            .expect("domain-separated BLAKE3 package identity must be nonzero");
        Self {
            name,
            source_lineage,
            identity,
        }
    }

    pub fn name(&self) -> &PackageName {
        &self.name
    }

    pub fn source_lineage(&self) -> &SourceLineage {
        &self.source_lineage
    }

    pub fn identity(&self) -> PackageKeyIdentity {
        self.identity
    }
}

fn is_snake_case(value: &str) -> bool {
    value.as_bytes().first().is_some_and(u8::is_ascii_lowercase)
        && !value.ends_with('_')
        && !value.contains("__")
        && value.chars().all(|character| {
            character.is_ascii_lowercase() || character.is_ascii_digit() || character == '_'
        })
}

// Length-prefixing each field prevents boundary collisions between the domain tag and package name.
fn hash_field(hasher: &mut wire::crypto::blake3::Hasher, bytes: &[u8]) {
    hasher.update(&(bytes.len() as u64).to_be_bytes());
    hasher.update(bytes);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn package_key_identity_matches_compiler_request_blake3_vectors() {
        let name = PackageName::parse("program").unwrap();
        let github = PackageKey::new(
            name.clone(),
            SourceLineage::git("https://github.com/example/pkg").unwrap(),
        );
        let ssh = PackageKey::new(
            name,
            SourceLineage::git("ssh://git@git.example:2222/org/pkg").unwrap(),
        );
        assert_eq!(
            crate::Hex(&github.identity().digest()).to_string(),
            "42be2ebbc6b873a7a921b50fb98f11e61a1b876cc1e5dad7437dd3b8871da6f2"
        );
        assert_eq!(
            crate::Hex(&ssh.identity().digest()).to_string(),
            "f4bbd55786769fc5cd7dc84ccdf017db1e7ee6ce55348837c1d05e94524192fa"
        );
    }
}
