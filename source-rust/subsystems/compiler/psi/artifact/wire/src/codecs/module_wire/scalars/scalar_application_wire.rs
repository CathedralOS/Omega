// Wire codec for `ScalarApplications`, encoding layout observations and constant-evaluation
// entries followed by nested scalar conditions and proof scope.

use super::super::super::super::CodecError;
use super::super::super::super::wire::{Reader, Writer};
use super::super::super::super::wire_fields::{Field, Id, Scalar, U32, wire_enum};
use super::super::callable_wire::Callable;
use terminal_psi::{LayoutMeasurement, ScalarApplication, ScalarApplications};

wire_enum! {
    Measurement: LayoutMeasurement, "LayoutMeasurement" {
        1 => Size,
        2 => Alignment,
    }
}

pub(crate) fn encode(
    writer: &mut Writer,
    applications: &ScalarApplications,
) -> Result<(), CodecError> {
    encode_with_names(writer, applications, None)
}

pub(crate) fn encode_with_names(
    writer: &mut Writer,
    applications: &ScalarApplications,
    local_names: Option<&[bool]>,
) -> Result<(), CodecError> {
    writer.len("scalar applications", applications.declarations().len())?;
    for application in applications.declarations() {
        match application {
            ScalarApplication::Missing => {
                return Err(CodecError::MalformedStructuralFoundation(
                    "scalar application catalog contains the absent sentinel",
                ));
            }
            ScalarApplication::LayoutObservation {
                subject,
                measurement,
                semantics_version,
                scalar_type,
            } => {
                writer.u8(1);
                Id::write(writer, subject)?;
                Measurement::write(writer, measurement)?;
                U32::write(writer, semantics_version)?;
                Scalar::write(writer, scalar_type)?;
            }
            ScalarApplication::Evaluate { entry, scalar_type } => {
                writer.u8(2);
                Callable::write(writer, entry)?;
                Scalar::write(writer, scalar_type)?;
            }
        }
    }
    super::super::scalar_condition_wire::encode(writer, &applications.conditions)?;
    super::super::proof_scope_wire::encode_with_names(
        writer,
        &applications.proof_scope,
        local_names,
    )
}

pub(crate) fn decode(reader: &mut Reader<'_>) -> Result<ScalarApplications, CodecError> {
    let mut applications = ScalarApplications::default();
    for _ in 0..reader.count()? {
        let declaration = match reader.u8()? {
            1 => ScalarApplication::LayoutObservation {
                subject: Id::read(reader)?,
                measurement: Measurement::read(reader)?,
                semantics_version: U32::read(reader)?,
                scalar_type: Scalar::read(reader)?,
            },
            2 => ScalarApplication::Evaluate {
                entry: Callable::read(reader)?,
                scalar_type: Scalar::read(reader)?,
            },
            tag => return Err(CodecError::InvalidTag("ScalarApplication", tag)),
        };
        applications
            .insert(declaration)
            .map_err(CodecError::MalformedStructuralFoundation)?;
    }
    applications.conditions = super::super::scalar_condition_wire::decode(reader)?;
    applications.proof_scope = super::super::proof_scope_wire::decode(reader)?;
    Ok(applications)
}
