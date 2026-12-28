// Source provenance records and their canonical length-prefixed identity encoding.
//
// We define the immutable provenance types shared across source admission and
// package verification: `PackageKeyIdentity` (rejecting the reserved all-zero
// digest), `PackageSourceConsumptionCommitment`, and `ConsumedSourceUnit` with
// its `ConsumedSourceUnitKind` coordinates. Each unit serializes to a canonical
// little-endian, length-prefixed byte sequence (`canonical_consumed_unit_bytes`,
// `append_canonical_consumed_unit`) and has a zero-allocation streaming hasher
// (`hash_canonical_consumed_unit`) plus BLAKE3 revision helpers
// (`source_content_digest`, `toolchain_source_revision_digest`,
// `toolchain_owned_identity_digest`).

// These records carry only content digests and validated coordinates — never
// file contents, filesystem authority, declaration lookup, or a source compiler
// continuation.

// Entry-contract source hashing lives in `entry_contract.rs`; streaming vs.
// materialized parity and coordinate validation tests live at the bottom of
// this file.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

mod entry_contract;
pub use entry_contract::entry_contract_digest;

#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record,
)]
pub enum DependencyScope {
    #[default]
    Product,
    Build,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PackageKeyIdentity([u8; 32]);

impl PackageKeyIdentity {
    pub fn from_digest(digest: [u8; 32]) -> Option<Self> {
        (digest != [0; 32]).then_some(Self(digest))
    }

    pub const fn digest(self) -> [u8; 32] {
        self.0
    }
}

impl record_storage::Record for PackageKeyIdentity {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.digest(), output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        Self::from_digest(record_storage::Record::read(input)?)
            .ok_or_else(|| input.error("package identity has the reserved zero digest"))
    }
}

/// Identifies the admitted package graph, root role and exact consumed source units.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PackageSourceConsumptionCommitment {
    digest: [u8; 32],
}

impl PackageSourceConsumptionCommitment {
    #[doc(hidden)]
    pub const fn from_retained_digest(digest: [u8; 32]) -> Self {
        Self { digest }
    }

    pub const fn digest(self) -> [u8; 32] {
        self.digest
    }
}

const SOURCE_CONTENT_DOMAIN: &[u8] = b"OMEGA-CONSUMED-SOURCE-CONTENT-V1\0";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ConsumedSourceUnitKind {
    PackageAuthored,
    PackageGenerated(DependencyScope),
    ToolchainVirtual,
    ToolchainOwned,
    ToolchainContract,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ConsumedSourceUnit {
    kind: ConsumedSourceUnitKind, // Origin class; determines whether `package` or `toolchain_namespace` must be `Some`.
    package: Option<PackageKeyIdentity>, // `Some` iff `kind` is `PackageAuthored` or `PackageGenerated(_)`.
    toolchain_namespace: Option<std::sync::Arc<str>>, // Non-empty `Some` iff `kind` is `ToolchainOwned` or `ToolchainContract`.
    relative_path: Vec<std::sync::Arc<str>>, // Non-empty path components; each component is non-empty.
    byte_count: u64,                         // Byte length of the consumed source unit.
    content_digest: [u8; 32], // Domain-separated BLAKE3 digest from `source_content_digest`.
}

impl ConsumedSourceUnit {
    #[doc(hidden)]
    pub fn from_retained(
        kind: ConsumedSourceUnitKind,
        package: Option<PackageKeyIdentity>,
        toolchain_namespace: Option<String>,
        relative_path: Vec<String>,
        byte_count: u64,
        content_digest: [u8; 32],
    ) -> Result<Self, &'static str> {
        let coordinates_match = match kind {
            ConsumedSourceUnitKind::PackageAuthored
            | ConsumedSourceUnitKind::PackageGenerated(_) => {
                package.is_some() && toolchain_namespace.is_none()
            }
            ConsumedSourceUnitKind::ToolchainOwned | ConsumedSourceUnitKind::ToolchainContract => {
                package.is_none()
                    && toolchain_namespace
                        .as_deref()
                        .is_some_and(|namespace| !namespace.is_empty())
            }
            ConsumedSourceUnitKind::ToolchainVirtual => {
                package.is_none() && toolchain_namespace.is_none()
            }
        };
        if !coordinates_match {
            return Err("consumed source unit kind disagrees with its retained coordinates");
        }
        if relative_path.is_empty() || relative_path.iter().any(|component| component.is_empty()) {
            return Err("consumed source unit retains a non-canonical relative path");
        }
        Ok(Self {
            kind,
            package,
            toolchain_namespace: toolchain_namespace.map(std::sync::Arc::from),
            relative_path: relative_path
                .into_iter()
                .map(std::sync::Arc::from)
                .collect(),
            byte_count,
            content_digest,
        })
    }

    pub const fn kind(&self) -> ConsumedSourceUnitKind {
        self.kind
    }

    pub const fn package(&self) -> Option<PackageKeyIdentity> {
        self.package
    }

    pub fn toolchain_namespace(&self) -> Option<&str> {
        self.toolchain_namespace.as_deref()
    }

    pub fn relative_path(&self) -> &[std::sync::Arc<str>] {
        &self.relative_path
    }

    pub const fn byte_count(&self) -> u64 {
        self.byte_count
    }

    pub const fn content_digest(&self) -> [u8; 32] {
        self.content_digest
    }
}

// :ConsumedUnitWireFormat — `canonical_consumed_unit_len`, `append_canonical_consumed_unit`,
// `hash_canonical_consumed_unit`, and `toolchain_owned_identity_digest` must emit the exact
// same little-endian length-prefixed layout byte-for-byte.
fn canonical_consumed_unit_len(unit: &ConsumedSourceUnit) -> usize {
    let mut len = 1 // kind
        + 1 // package tag
        + usize::from(unit.package.is_some()) * (8 + 32)
        + 1 // namespace tag
        + unit.toolchain_namespace.as_ref().map_or(0, |ns| 8 + ns.len())
        + 8 // component count
        + 8 // byte_count
        + 8 // content_digest length
        + 32; // content_digest
    for component in &unit.relative_path {
        len += 8 + component.len();
    }
    len
}

pub fn canonical_consumed_unit_bytes(unit: &ConsumedSourceUnit) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(canonical_consumed_unit_len(unit));
    append_canonical_consumed_unit(&mut bytes, unit);
    bytes
}

// :ConsumedUnitWireFormat
pub fn append_canonical_consumed_unit(bytes: &mut Vec<u8>, unit: &ConsumedSourceUnit) {
    bytes.reserve(canonical_consumed_unit_len(unit));
    bytes.push(match unit.kind {
        ConsumedSourceUnitKind::PackageAuthored => 0,
        ConsumedSourceUnitKind::PackageGenerated(DependencyScope::Product) => 1,
        ConsumedSourceUnitKind::PackageGenerated(DependencyScope::Build) => 4,
        ConsumedSourceUnitKind::ToolchainVirtual => 2,
        ConsumedSourceUnitKind::ToolchainOwned => 3,
        ConsumedSourceUnitKind::ToolchainContract => 5,
    });
    match unit.package {
        None => bytes.push(0),
        Some(package) => {
            bytes.push(1);
            append_field(bytes, &package.digest());
        }
    }
    match &unit.toolchain_namespace {
        None => bytes.push(0),
        Some(namespace) => {
            bytes.push(1);
            append_field(bytes, namespace.as_bytes());
        }
    }
    bytes.extend_from_slice(
        &u64::try_from(unit.relative_path.len())
            .expect("consumed source path component count fits u64")
            .to_le_bytes(),
    );
    for component in &unit.relative_path {
        append_field(bytes, component.as_bytes());
    }
    bytes.extend_from_slice(&unit.byte_count.to_le_bytes());
    append_field(bytes, &unit.content_digest);
}

// :ConsumedUnitWireFormat
/// Stream a length-prefixed canonical `ConsumedSourceUnit` directly into
/// `digest` without allocating an intermediate byte buffer. Matches
/// `digest.bytes(&canonical_consumed_unit_bytes(unit))` byte-for-byte.
pub fn hash_canonical_consumed_unit(
    digest: &mut wire::digest_encoder::DomainDigestEncoder,
    unit: &ConsumedSourceUnit,
) {
    digest.u64(
        u64::try_from(canonical_consumed_unit_len(unit))
            .expect("consumed source unit byte length fits u64"),
    );
    digest.byte(match unit.kind {
        ConsumedSourceUnitKind::PackageAuthored => 0,
        ConsumedSourceUnitKind::PackageGenerated(DependencyScope::Product) => 1,
        ConsumedSourceUnitKind::PackageGenerated(DependencyScope::Build) => 4,
        ConsumedSourceUnitKind::ToolchainVirtual => 2,
        ConsumedSourceUnitKind::ToolchainOwned => 3,
        ConsumedSourceUnitKind::ToolchainContract => 5,
    });
    match unit.package {
        None => digest.byte(0),
        Some(package) => {
            digest.byte(1);
            digest.bytes(&package.digest());
        }
    }
    match &unit.toolchain_namespace {
        None => digest.byte(0),
        Some(namespace) => {
            digest.byte(1);
            digest.bytes(namespace.as_bytes());
        }
    }
    digest.u64(
        u64::try_from(unit.relative_path.len())
            .expect("consumed source path component count fits u64"),
    );
    for component in &unit.relative_path {
        digest.bytes(component.as_bytes());
    }
    digest.u64(unit.byte_count);
    digest.bytes(&unit.content_digest);
}

/// Match retained source bytes without reopening a source file. Declaration
/// descriptions and their exact toolchain owners must commit to the same
/// revision using the producer's existing framing.
pub fn toolchain_source_revision_digest(custody_entry: &[u8]) -> [u8; 32] {
    let mut digest = wire::crypto::blake3::Hasher::new();
    digest.update(b"OMEGA-PACKAGE-REVIEW-TOOLCHAIN-SOURCE\0");
    digest.update(
        &u64::try_from(custody_entry.len())
            .expect("canonical source custody entry length fits u64")
            .to_le_bytes(),
    );
    digest.update(custody_entry);
    digest.finalize().into()
}

fn append_field(output: &mut Vec<u8>, bytes: &[u8]) {
    output.extend_from_slice(
        &u64::try_from(bytes.len())
            .expect("source commitment field length fits u64")
            .to_le_bytes(),
    );
    output.extend_from_slice(bytes);
}

pub fn source_content_digest(source: &[u8]) -> [u8; 32] {
    let byte_count = u64::try_from(source.len()).expect("source byte length fits u64");
    let mut digest = wire::crypto::blake3::Hasher::new();
    digest.update(SOURCE_CONTENT_DOMAIN);
    digest.update(&byte_count.to_le_bytes());
    digest.update(source);
    digest.finalize().into()
}

// :ConsumedUnitWireFormat
/// Identify one immutable bundled definition using the same framing that
/// source admission publishes. The caller supplies explicit bytes; this does
/// not open a source file, admit a declaration or establish package authority.
pub fn toolchain_owned_identity_digest(
    namespace: &str,
    relative_path: Vec<String>,
    source: &[u8],
) -> Result<[u8; 32], &'static str> {
    let canonical_component = |component: &str| {
        !component.is_empty()
            && !matches!(component, "." | "..")
            && !component.contains(['/', '\\'])
    };
    if !canonical_component(namespace) || relative_path.is_empty() {
        return Err("toolchain-owned source has a noncanonical namespace or relative path");
    }
    let mut entry_len: usize = 1 // kind = ToolchainOwned (3)
        + 1 // package = None (0)
        + 1 // namespace = Some (1)
        + 8 + namespace.len()
        + 8 // relative_path.len()
        + 8 // byte_count
        + 8 + 32; // content_digest
    for component in &relative_path {
        if !canonical_component(component) {
            return Err("toolchain-owned source has a noncanonical namespace or relative path");
        }
        entry_len += 8 + component.len();
    }
    let byte_count = u64::try_from(source.len()).map_err(|_| "source byte length exceeds u64")?;
    let content_digest = source_content_digest(source);
    let mut digest = wire::crypto::blake3::Hasher::new();
    digest.update(b"OMEGA-PACKAGE-REVIEW-TOOLCHAIN-SOURCE\0");
    digest.update(
        &u64::try_from(entry_len)
            .expect("canonical source custody entry length fits u64")
            .to_le_bytes(),
    );
    digest.update(&[3u8, 0u8, 1u8]);
    hash_field(&mut digest, namespace.as_bytes());
    digest.update(
        &u64::try_from(relative_path.len())
            .expect("consumed source path component count fits u64")
            .to_le_bytes(),
    );
    for component in &relative_path {
        hash_field(&mut digest, component.as_bytes());
    }
    digest.update(&byte_count.to_le_bytes());
    hash_field(&mut digest, &content_digest);
    Ok(digest.finalize().into())
}

fn hash_field(digest: &mut wire::crypto::blake3::Hasher, bytes: &[u8]) {
    digest.update(
        &u64::try_from(bytes.len())
            .expect("source commitment field length fits u64")
            .to_le_bytes(),
    );
    digest.update(bytes);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn streaming_toolchain_owned_identity_matches_materialized_encoding() {
        let source = b"machine main() {}\n";
        let path = vec!["core".to_owned(), "math.omg".to_owned()];
        let streamed = toolchain_owned_identity_digest("omega", path.clone(), source).unwrap();
        let unit = ConsumedSourceUnit::from_retained(
            ConsumedSourceUnitKind::ToolchainOwned,
            None,
            Some("omega".to_owned()),
            path,
            source.len() as u64,
            source_content_digest(source),
        )
        .unwrap();
        let bytes = canonical_consumed_unit_bytes(&unit);
        assert_eq!(bytes.len(), canonical_consumed_unit_len(&unit));
        assert_eq!(streamed, toolchain_source_revision_digest(&bytes));
    }

    #[test]
    fn rejects_invalid_coordinates_and_noncanonical_toolchain_paths() {
        assert!(PackageKeyIdentity::from_digest([0; 32]).is_none());
        let package = PackageKeyIdentity::from_digest([7; 32]).unwrap();
        assert!(
            ConsumedSourceUnit::from_retained(
                ConsumedSourceUnitKind::PackageAuthored,
                None,
                None,
                vec!["a.omg".into()],
                0,
                [0; 32],
            )
            .is_err()
        );
        assert!(
            ConsumedSourceUnit::from_retained(
                ConsumedSourceUnitKind::ToolchainOwned,
                Some(package),
                Some("ns".into()),
                vec!["a.omg".into()],
                0,
                [0; 32],
            )
            .is_err()
        );
        assert!(toolchain_owned_identity_digest("..", vec!["a.omg".into()], b"").is_err());
        assert!(toolchain_owned_identity_digest("ns", vec!["a/b.omg".into()], b"").is_err());
    }

    #[test]
    fn streaming_hash_canonical_consumed_unit_matches_materialized_bytes() {
        let package = PackageKeyIdentity::from_digest([9; 32]).unwrap();
        let cases = [
            ConsumedSourceUnit::from_retained(
                ConsumedSourceUnitKind::PackageAuthored,
                Some(package),
                None,
                vec!["src".into(), "main.omg".into()],
                42,
                [1; 32],
            )
            .unwrap(),
            ConsumedSourceUnit::from_retained(
                ConsumedSourceUnitKind::PackageGenerated(DependencyScope::Product),
                Some(package),
                None,
                vec![".omega".into(), "generated".into(), "gen.omg".into()],
                10,
                [2; 32],
            )
            .unwrap(),
            ConsumedSourceUnit::from_retained(
                ConsumedSourceUnitKind::PackageGenerated(DependencyScope::Build),
                Some(package),
                None,
                vec![".omega".into(), "generated".into(), "build.omg".into()],
                11,
                [3; 32],
            )
            .unwrap(),
            ConsumedSourceUnit::from_retained(
                ConsumedSourceUnitKind::ToolchainVirtual,
                None,
                None,
                vec!["prelude.omg".into()],
                7,
                [4; 32],
            )
            .unwrap(),
            ConsumedSourceUnit::from_retained(
                ConsumedSourceUnitKind::ToolchainOwned,
                None,
                Some("omega".into()),
                vec!["core".into(), "math.omg".into()],
                99,
                [5; 32],
            )
            .unwrap(),
            ConsumedSourceUnit::from_retained(
                ConsumedSourceUnitKind::ToolchainContract,
                None,
                Some("host".into()),
                vec!["fs.omg".into()],
                55,
                [6; 32],
            )
            .unwrap(),
        ];
        for unit in &cases {
            let mut materialized = wire::digest_encoder::DomainDigestEncoder::new(b"test-domain\0");
            materialized.bytes(&canonical_consumed_unit_bytes(unit));
            let mut streamed = wire::digest_encoder::DomainDigestEncoder::new(b"test-domain\0");
            hash_canonical_consumed_unit(&mut streamed, unit);
            assert_eq!(streamed.finish(), materialized.finish());
        }
    }
}
