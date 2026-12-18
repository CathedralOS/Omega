// Deterministic custody addressing for published local snapshots in `local::snapshot`.

use crate::source_acquisition::identity::SourceContentDigest;
use crate::source_acquisition::identity::digest::format_sha256;
use crate::source_acquisition::limits::LOCAL_SNAPSHOT_CUSTODY_POLICY;
use std::path::Path;

pub(crate) struct LocalSnapshotAddress {
    custody_identity: String, // Hex digest of policy, canonical origin bytes, and content digest.
}

impl LocalSnapshotAddress {
    pub(crate) fn new(canonical_origin: &Path, content: &SourceContentDigest) -> Self {
        let mut hasher = crate::source_acquisition::digest_encoder::DomainDigestEncoder::new(b"");
        hasher.bytes(LOCAL_SNAPSHOT_CUSTODY_POLICY);
        hasher.bytes(canonical_origin.as_os_str().as_encoded_bytes());
        hasher.bytes(content.digest());
        Self {
            custody_identity: format_sha256(&hasher.finish()),
        }
    }

    pub(crate) fn custody_identity(&self) -> &str {
        &self.custody_identity
    }

    pub(crate) fn publication_name(&self) -> String {
        let mut name = String::with_capacity("source-v2-".len() + self.custody_identity.len());
        name.push_str("source-v2-");
        name.push_str(&self.custody_identity);
        name
    }

    pub(crate) fn lock_name(&self) -> String {
        let mut name =
            String::with_capacity("source-v2-".len() + self.custody_identity.len() + ".lock".len());
        name.push_str("source-v2-");
        name.push_str(&self.custody_identity);
        name.push_str(".lock");
        name
    }
}
