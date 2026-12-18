// Wire codecs for `TerminalOpaqueRepresentation`, `SelectedOpaqueApplication`, and its origin,
// lifecycle, and copy-disposition enums.

use super::super::super::super::wire_fields::{
    Bytes, Field, Id, Index, Text, U16, U64, wire_enum, wire_record,
};
use super::super::{CodecError, Reader, Writer};
use application_identity::opaque_representations::OpaqueRepresentationApplicationOrigin;
use application_identity::opaque_representations::OpaqueRepresentationCopyDisposition;
use application_identity::opaque_representations::OpaqueRepresentationLifecycleDisposition;
use application_identity::opaque_representations::SelectedOpaqueApplication;
use terminal_psi::TerminalOpaqueRepresentation;

wire_record! {
    Representation: TerminalOpaqueRepresentation {
        opaque: Id, carrier: Id,
        opaque_storage_identity: Index, carrier_storage_identity: Index,
        application: Application
    }
    Application: SelectedOpaqueApplication {
        opaque_identity: Text, carrier_identity: Text, conformance_identity: Text,
        application_report_fingerprint: U64, conformance_application_commitment: Digest,
        identity_encoding: Bytes, schema_version: U16,
        origin: Origin, lifecycle: Lifecycle, copy_disposition: CopyDisposition,
        selected_application_commitment: Digest,
    }
}

wire_enum! {
    Origin: OpaqueRepresentationApplicationOrigin, "opaque representation origin" { 1 => NamedConformance, }
    Lifecycle: OpaqueRepresentationLifecycleDisposition, "opaque representation lifecycle" { 1 => Inert, }
    CopyDisposition: OpaqueRepresentationCopyDisposition, "opaque representation copy disposition" {
        1 => PlacementOnly, 2 => CheckedSemanticCopy,
    }
}

struct Digest;
impl Field<[u8; 32]> for Digest {
    fn write(writer: &mut Writer, value: &[u8; 32]) -> Result<(), CodecError> {
        writer.bytes(value);
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<[u8; 32], CodecError> {
        reader.array()
    }
}
