// Encodes and decodes boundary reference-output mappings and their lifetime dependencies for
// `structural_signature_wire`.

use super::super::structural_place_wire::{decode_structural_path, encode_structural_path};
use super::{Access, CodecError, Field, List, Path, Reader, U32, Writer, wire_enum, wire_record};
use terminal_psi::{
    BoundaryLifetimeDependency, BoundaryReferenceDestination, BoundaryReferenceOutput,
};

pub(crate) use psi_callable_encoding::signatures::{decode_dependency, encode_dependency};

wire_enum! {
    Destination: BoundaryReferenceDestination, "BoundaryReferenceDestination" {
        0 => Parameter(position: U32),
    }
}

struct Dependency;
impl Field<BoundaryLifetimeDependency> for Dependency {
    fn write(writer: &mut Writer, value: &BoundaryLifetimeDependency) -> Result<(), CodecError> {
        encode_dependency(writer, value, |writer, path| {
            encode_structural_path(writer, "boundary reference lifetime path", path)
        })
    }
    fn read(reader: &mut Reader<'_>) -> Result<BoundaryLifetimeDependency, CodecError> {
        decode_dependency(reader, decode_structural_path)
    }
}

wire_record! {
    ReferenceOutput: BoundaryReferenceOutput {
        destination: Destination,
        path: Path,
        access: Access,
        dependencies: List<Dependency>,
    }
}
