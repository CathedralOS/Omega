// Defines selected opaque-representation applications, their lifecycle and copy
// dispositions, and the domain-separated commitment validating them.
use ::wire::digest_encoder::DomainDigestEncoder;

pub const OPAQUE_REPRESENTATION_APPLICATION_SCHEMA_VERSION: u16 = 1;

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum OpaqueRepresentationLifecycleDisposition {
    Inert,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum OpaqueRepresentationCopyDisposition {
    PlacementOnly,
    CheckedSemanticCopy,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum OpaqueRepresentationApplicationOrigin {
    NamedConformance,
}

// @Volatile: domain tag (`omega.opaque-representation-application.v1`), schema
// version, and variant discriminant bytes must stay in sync with publishers and
// receivers validating `SelectedOpaqueApplication::selected_application_commitment`.
pub fn selected_application_commitment(
    conformance_application_commitment: [u8; 32],
    lifecycle: OpaqueRepresentationLifecycleDisposition,
    copy_disposition: OpaqueRepresentationCopyDisposition,
    origin: OpaqueRepresentationApplicationOrigin,
) -> [u8; 32] {
    let mut digest = DomainDigestEncoder::new(b"omega.opaque-representation-application.v1");
    digest.u16(OPAQUE_REPRESENTATION_APPLICATION_SCHEMA_VERSION);
    digest.byte(match origin {
        OpaqueRepresentationApplicationOrigin::NamedConformance => 1,
    });
    digest.byte(match lifecycle {
        OpaqueRepresentationLifecycleDisposition::Inert => 1,
    });
    digest.byte(match copy_disposition {
        OpaqueRepresentationCopyDisposition::PlacementOnly => 1,
        OpaqueRepresentationCopyDisposition::CheckedSemanticCopy => 2,
    });
    digest.raw(&conformance_application_commitment);
    digest.finish()
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct SelectedOpaqueApplication {
    pub opaque_identity: Box<str>,                    // Must be non-empty.
    pub carrier_identity: Box<str>,                   // Must be non-empty.
    pub conformance_identity: Box<str>,               // Must be non-empty.
    pub application_report_fingerprint: u64,          // FNV-1a digest of `identity_encoding`.
    pub conformance_application_commitment: [u8; 32], // Source-v4 commitment of `identity_encoding`.
    pub identity_encoding: Vec<u8>,                   // Non-empty Source-v4 preimage.
    pub schema_version: u16, // Must equal `OPAQUE_REPRESENTATION_APPLICATION_SCHEMA_VERSION`.
    pub origin: OpaqueRepresentationApplicationOrigin,
    pub lifecycle: OpaqueRepresentationLifecycleDisposition,
    pub copy_disposition: OpaqueRepresentationCopyDisposition,
    pub selected_application_commitment: [u8; 32], // Digest from `selected_application_commitment`.
}

impl SelectedOpaqueApplication {
    pub fn validate_identity_encoding(&self) -> Result<(), String> {
        if self.opaque_identity.is_empty()
            || self.carrier_identity.is_empty()
            || self.conformance_identity.is_empty()
            || self.identity_encoding.is_empty()
            || self.schema_version != OPAQUE_REPRESENTATION_APPLICATION_SCHEMA_VERSION
        {
            return Err("opaque representation lost its complete selected application".into());
        }
        let (report, commitment) =
            crate::conformance_identity::source_identity_commitments(&self.identity_encoding);
        if report != self.application_report_fingerprint
            || commitment != self.conformance_application_commitment
        {
            return Err("opaque representation changed its Source-v4 identity preimage".into());
        }
        if selected_application_commitment(
            commitment,
            self.lifecycle,
            self.copy_disposition,
            self.origin,
        ) != self.selected_application_commitment
        {
            return Err(
                "opaque representation changed its complete selected-application commitment".into(),
            );
        }
        Ok(())
    }
}
