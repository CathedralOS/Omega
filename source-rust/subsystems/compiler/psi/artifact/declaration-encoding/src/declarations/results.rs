//! Scalar and structural results carried by calls and dynamic dispatch slots.

// Support codec for boundary machine call results, path qualifications, and
// structural multiplicity tags.

use crate::CodecError;
use crate::fields::{Field, Id, Ids, List, Scalar, wire_enum, wire_record};
use crate::wire::{Reader, Writer};
use semantic_vocabulary::QualifiedScalarType;
use terminal_psi::{
    BoundaryMachineResult, BoundaryStructuralResultDeclaration, StructuralMultiplicity,
    StructuralPathQualification,
};

pub type QualificationPath = crate::fields::Path<{ crate::fields::QUALIFICATION_PATH }>;

pub struct QualificationSet;
impl Field<semantic_vocabulary::ScalarQualificationSetId> for QualificationSet {
    fn write(
        writer: &mut Writer,
        value: &semantic_vocabulary::ScalarQualificationSetId,
    ) -> Result<(), CodecError> {
        writer.qualification_set(*value);
        Ok(())
    }
    fn read(
        reader: &mut Reader<'_>,
    ) -> Result<semantic_vocabulary::ScalarQualificationSetId, CodecError> {
        reader.qualification_set()
    }
}

pub struct PathQualification;
impl Field<StructuralPathQualification> for PathQualification {
    #[inline]
    fn write(writer: &mut Writer, value: &StructuralPathQualification) -> Result<(), CodecError> {
        if writer.has_id_widths() {
            QualificationPath::write(writer, &value.path)?;
            return Id::write(writer, &value.domain);
        }
        let domain_bytes = value.domain.get().to_le_bytes();
        match value.path.as_ref() {
            [] => {
                writer.bytes(&[
                    0,
                    0,
                    0,
                    0,
                    domain_bytes[0],
                    domain_bytes[1],
                    domain_bytes[2],
                    domain_bytes[3],
                    domain_bytes[4],
                    domain_bytes[5],
                    domain_bytes[6],
                    domain_bytes[7],
                ]);
                Ok(())
            }
            [terminal_psi::StructuralPathSegment::Field(field)] => {
                let field_bytes = field.0.to_le_bytes();
                writer.bytes(&[
                    1,
                    0,
                    0,
                    0,
                    terminal_psi::structural_path_encoding::SegmentTag::Field as u8,
                    field_bytes[0],
                    field_bytes[1],
                    field_bytes[2],
                    field_bytes[3],
                    domain_bytes[0],
                    domain_bytes[1],
                    domain_bytes[2],
                    domain_bytes[3],
                    domain_bytes[4],
                    domain_bytes[5],
                    domain_bytes[6],
                    domain_bytes[7],
                ]);
                Ok(())
            }
            _ => {
                QualificationPath::write(writer, &value.path)?;
                Id::write(writer, &value.domain)
            }
        }
    }

    #[inline(always)]
    fn read(reader: &mut Reader<'_>) -> Result<StructuralPathQualification, CodecError> {
        if !reader.has_id_widths()
            && let Some(prefix) = reader.peek_chunk::<5>()
        {
            match prefix[0] {
                0 if prefix[1] == 0 && prefix[2] == 0 && prefix[3] == 0 => {
                    if let Some(chunk) = reader.peek_chunk::<12>() {
                        let raw_domain = u64::from_le_bytes([
                            chunk[4], chunk[5], chunk[6], chunk[7], chunk[8], chunk[9], chunk[10],
                            chunk[11],
                        ]);
                        if let Some(domain) =
                            semantic_vocabulary::StructuralDomainId::new(raw_domain)
                        {
                            reader.skip(12);
                            return Ok(StructuralPathQualification {
                                path: Vec::new().into(),
                                domain,
                            });
                        }
                    }
                }
                1 if prefix[1] == 0 && prefix[2] == 0 && prefix[3] == 0 && prefix[4] == 1 => {
                    if let Some(chunk) = reader.peek_chunk::<17>() {
                        let field_index =
                            u32::from_le_bytes([chunk[5], chunk[6], chunk[7], chunk[8]]);
                        let raw_domain = u64::from_le_bytes([
                            chunk[9], chunk[10], chunk[11], chunk[12], chunk[13], chunk[14],
                            chunk[15], chunk[16],
                        ]);
                        if let Some(domain) =
                            semantic_vocabulary::StructuralDomainId::new(raw_domain)
                        {
                            reader.skip(17);
                            return Ok(StructuralPathQualification {
                                path: vec![terminal_psi::StructuralPathSegment::Field(
                                    terminal_psi::TerminalIdentityIndex(field_index),
                                )]
                                .into(),
                                domain,
                            });
                        }
                    }
                }
                2 if prefix[1] == 0 && prefix[2] == 0 && prefix[3] == 0 && prefix[4] == 1 => {
                    if let Some(chunk) = reader.peek_chunk::<22>()
                        && chunk[9] == 1
                    {
                        let first_field =
                            u32::from_le_bytes([chunk[5], chunk[6], chunk[7], chunk[8]]);
                        let second_field =
                            u32::from_le_bytes([chunk[10], chunk[11], chunk[12], chunk[13]]);
                        let raw_domain = u64::from_le_bytes([
                            chunk[14], chunk[15], chunk[16], chunk[17], chunk[18], chunk[19],
                            chunk[20], chunk[21],
                        ]);
                        if let Some(domain) =
                            semantic_vocabulary::StructuralDomainId::new(raw_domain)
                        {
                            reader.skip(22);
                            return Ok(StructuralPathQualification {
                                path: vec![
                                    terminal_psi::StructuralPathSegment::Field(
                                        terminal_psi::TerminalIdentityIndex(first_field),
                                    ),
                                    terminal_psi::StructuralPathSegment::Field(
                                        terminal_psi::TerminalIdentityIndex(second_field),
                                    ),
                                ]
                                .into(),
                                domain,
                            });
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(StructuralPathQualification {
            path: QualificationPath::read(reader)?,
            domain: Id::read(reader)?,
        })
    }
}

wire_record! {
        StructuralResult: BoundaryStructuralResultDeclaration {
            structural_type: Id,
            multiplicity: Multiplicity,
            qualifications: Ids,
            projected_qualifications: List<PathQualification, 12>,
        }
}

pub fn encode_scalar_secrecy(writer: &mut Writer, secrecy: semantic_vocabulary::ScalarSecrecy) {
    writer.u8(match secrecy {
        semantic_vocabulary::ScalarSecrecy::Public => 0,
        semantic_vocabulary::ScalarSecrecy::Secret => 1,
    });
}

pub fn decode_scalar_secrecy(
    reader: &mut Reader<'_>,
) -> Result<semantic_vocabulary::ScalarSecrecy, CodecError> {
    match reader.u8()? {
        0 => Ok(semantic_vocabulary::ScalarSecrecy::Public),
        1 => Ok(semantic_vocabulary::ScalarSecrecy::Secret),
        tag => Err(CodecError::InvalidTag("ScalarSecrecy", tag)),
    }
}

pub struct ScalarSecrecyField;
impl Field<semantic_vocabulary::ScalarSecrecy> for ScalarSecrecyField {
    fn write(
        writer: &mut Writer,
        value: &semantic_vocabulary::ScalarSecrecy,
    ) -> Result<(), CodecError> {
        encode_scalar_secrecy(writer, *value);
        Ok(())
    }

    fn read(reader: &mut Reader<'_>) -> Result<semantic_vocabulary::ScalarSecrecy, CodecError> {
        decode_scalar_secrecy(reader)
    }
}

pub struct QualifiedScalar;
impl Field<QualifiedScalarType> for QualifiedScalar {
    fn write(writer: &mut Writer, value: &QualifiedScalarType) -> Result<(), CodecError> {
        Scalar::write(writer, &value.scalar_type)?;
        QualificationSet::write(writer, &value.qualifications)?;
        ScalarSecrecyField::write(writer, &value.secrecy)
    }

    fn read(reader: &mut Reader<'_>) -> Result<QualifiedScalarType, CodecError> {
        Ok(QualifiedScalarType {
            scalar_type: Scalar::read(reader)?,
            qualifications: QualificationSet::read(reader)?,
            secrecy: ScalarSecrecyField::read(reader)?,
        })
    }
}

wire_enum! {
    CallResult: BoundaryMachineResult, "BoundaryMachineResult" {
        0 => Unit,
        1 => Scalar(result: QualifiedScalar),
        2 => Structural(result: StructuralResult),
    }
    Multiplicity: StructuralMultiplicity, "StructuralMultiplicity" {
        1 => Unrestricted,
        2 => Affine,
        3 => Linear,
    }
}

pub fn encode_multiplicity(writer: &mut Writer, multiplicity: StructuralMultiplicity) {
    let _ = Multiplicity::write(writer, &multiplicity);
}

pub fn decode_multiplicity(reader: &mut Reader<'_>) -> Result<StructuralMultiplicity, CodecError> {
    Multiplicity::read(reader)
}
