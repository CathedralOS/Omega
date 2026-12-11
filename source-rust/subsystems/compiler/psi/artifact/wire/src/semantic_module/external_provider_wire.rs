use super::CodecError;
use super::wire::{Reader, Writer};
use super::wire_fields::{
    ExternalPackage, Field, I64, Index, MachineDeclaration, Nominal, Optional, Text, wire_enum,
    wire_record,
};
use semantic_vocabulary::ExternalBindingIdentity;
use terminal_psi::{ExternalProviderConformance, ExternalProviderOwner, ExternalRequirementSchema};

struct ExternalNumeric;
impl Field<Option<numerics::intrinsics::NumericIntrinsic>> for ExternalNumeric {
    fn write(
        writer: &mut Writer,
        value: &Option<numerics::intrinsics::NumericIntrinsic>,
    ) -> Result<(), CodecError> {
        // Validate canonical encoding before writing the presence flag so
        // invalid external numeric meanings fail without partial wire writes.
        let encoded = match value {
            None => None,
            Some(meaning) => Some(meaning.canonical_encoding().ok_or(
                CodecError::MalformedStructuralFoundation(
                    "invalid external provider numeric meaning",
                ),
            )?),
        };
        writer.boolean(encoded.is_some());
        if let Some(bytes) = encoded {
            writer.bytes(&bytes);
        }
        Ok(())
    }
    fn read(
        reader: &mut Reader<'_>,
    ) -> Result<Option<numerics::intrinsics::NumericIntrinsic>, CodecError> {
        if !reader.boolean()? {
            return Ok(None);
        }
        numerics::intrinsics::NumericIntrinsic::from_canonical_encoding(reader.array()?)
            .map(Some)
            .ok_or(CodecError::MalformedStructuralFoundation(
                "invalid external provider numeric meaning",
            ))
    }
}

wire_enum! {
    Binding: ExternalBindingIdentity, "external provider binding" {
        2 => Syscall { number: I64 },
        3 => CompilerIntrinsic,
        4 => VtableSlot { index: I64 },
        5 => VtableField { field: Text },
        6 => TableFunction { field: Text },
    }
}

wire_record! {
    Schema: ExternalRequirementSchema { identity: Index, method: Index, owner: Index }
    Owner: ExternalProviderOwner {
        declaration: Nominal,
        identity: Index,
        package: ExternalPackage,
    }
    Conformance: ExternalProviderConformance {
        requirement: Nominal,
        requirement_identity: Index,
        requirement_package: ExternalPackage,
        requirement_schema: Optional<Schema>,
        numeric_intrinsic: ExternalNumeric,
        sealed_intrinsic: Optional<crate::service_schema_wire::SealedIntrinsic>,
        target: Optional<Text>,
        realization: MachineDeclaration,
        realization_package: ExternalPackage,
        provider: Optional<Owner>,
        binding: Binding,
    }
}

pub(crate) fn encode(
    writer: &mut Writer,
    candidate: &ExternalProviderConformance,
) -> Result<(), CodecError> {
    Conformance::write(writer, candidate)
}

pub(crate) fn decode(reader: &mut Reader<'_>) -> Result<ExternalProviderConformance, CodecError> {
    Conformance::read(reader)
}
