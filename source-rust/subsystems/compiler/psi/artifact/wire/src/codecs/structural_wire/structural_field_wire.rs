// Encodes and decodes structural field declarations, field type variants, and byte-sequence
// carriers, re-exporting shared canonical field-path codecs from `psi_declaration_encoding`.

use semantic_vocabulary::{BoundedIntegerType, ScalarRefinement};
use terminal_psi::{
    BindingRelevance, ByteSequenceCarrier, ByteSequencePredicateSet, StructuralFieldDeclaration,
    StructuralFieldType, TerminalIdentityIndex,
};

use super::CodecError;
use super::wire::{Reader, Writer};
use super::wire_fields::{
    Field, FloatFormatField, Id, Index, Integer, IntegerTypeField, Optional, OptionalAccess,
    OptionalId, Proposition, Scalar, U64, wire_enum,
};

pub(crate) use psi_declaration_encoding::structural_fields::*;

wire_enum! {
    Carrier: ByteSequenceCarrier, "ByteSequenceCarrier" {
        1 => BorrowedView { access: OptionalAccess },
        2 => BoundedOwned { capacity: U64 },
        3 => BoundedView { access: OptionalAccess, capacity: U64 },
    }
    Relevance: BindingRelevance, "BindingRelevance" {
        1 => Relevant,
        2 => Erased,
    }
}

#[cfg(test)]
pub(crate) fn decode_byte_sequence_carrier(
    reader: &mut Reader<'_>,
) -> Result<ByteSequenceCarrier, CodecError> {
    Carrier::read(reader)
}

struct BoundedInt;
impl Field<BoundedIntegerType> for BoundedInt {
    fn write(writer: &mut Writer, value: &BoundedIntegerType) -> Result<(), CodecError> {
        IntegerTypeField::write(writer, &value.integer_type())?;
        Integer::write(writer, &value.minimum())?;
        Integer::write(writer, &value.maximum())
    }
    fn read(reader: &mut Reader<'_>) -> Result<BoundedIntegerType, CodecError> {
        BoundedIntegerType::new(
            IntegerTypeField::read(reader)?,
            Integer::read(reader)?,
            Integer::read(reader)?,
        )
        .map_err(CodecError::MalformedProposition)
    }
}

pub(crate) fn encode_structural_field(
    writer: &mut Writer,
    field: &StructuralFieldDeclaration,
) -> Result<(), CodecError> {
    Id::write(writer, &field.id)?;
    Index::write(writer, &field.identity)?;
    Index::write(writer, &field.declaration_identity)?;
    Relevance::write(writer, &field.relevance)?;
    OptionalId::write(writer, &field.inline_carrier)?;
    encode_structural_field_type(writer, &field.field_type)
}

pub(crate) fn decode_structural_field(
    reader: &mut Reader<'_>,
) -> Result<StructuralFieldDeclaration, CodecError> {
    Ok(StructuralFieldDeclaration {
        id: Id::read(reader)?,
        identity: Index::read(reader)?,
        declaration_identity: Index::read(reader)?,
        relevance: Relevance::read(reader)?,
        inline_carrier: OptionalId::read(reader)?,
        field_type: decode_structural_field_type(reader)?,
        // Storage layout is populated by layout resolution rather than serialized per field.
        storage: None,
    })
}

// @Volatile: Live tags `1..=6` and `8..=10` (with tags `7` and `11` retired) are fixed
// by `encoding.md`. `Erased` (tag 3) carries `Optional<Scalar>`, and `ByteSequence` (tag 5)
// carries its carrier plus a `u8` predicate bitmask (`0` for unpredicated).
pub(crate) fn encode_structural_field_type(
    writer: &mut Writer,
    field_type: &StructuralFieldType,
) -> Result<(), CodecError> {
    match field_type {
        StructuralFieldType::Scalar(scalar) => {
            writer.u8(1);
            Scalar::write(writer, scalar)
        }
        StructuralFieldType::Structural(id) => {
            writer.u8(2);
            Id::write(writer, id)
        }
        StructuralFieldType::Erased {
            type_identity,
            scalar,
        } => {
            writer.u8(3);
            Index::write(writer, type_identity)?;
            Optional::<Scalar>::write(writer, scalar)
        }
        StructuralFieldType::IeeeFloat(format) => {
            writer.u8(4);
            FloatFormatField::write(writer, format)
        }
        StructuralFieldType::ByteSequence(carrier) => {
            writer.u8(5);
            Carrier::write(writer, carrier)?;
            writer.u8(0);
            Ok(())
        }
        StructuralFieldType::BoundedInteger(bounded) => {
            writer.u8(6);
            BoundedInt::write(writer, bounded)
        }
        StructuralFieldType::PredicateByteSequence {
            carrier,
            predicates,
        } => {
            if predicates.is_empty() {
                return Err(CodecError::InvalidTag("ByteSequencePredicateSet", 0));
            }
            writer.u8(5);
            Carrier::write(writer, carrier)?;
            writer.u8(predicates.bits());
            Ok(())
        }
        StructuralFieldType::Atomic(scalar) => {
            writer.u8(8);
            Scalar::write(writer, scalar)
        }
        StructuralFieldType::RefinedScalar(refinement) => {
            writer.u8(9);
            Scalar::write(writer, &refinement.carrier())?;
            Proposition::write(writer, refinement.predicate())
        }
        StructuralFieldType::AtomicBoundedInteger(bounded) => {
            writer.u8(10);
            BoundedInt::write(writer, bounded)
        }
    }
}

pub(crate) fn decode_structural_field_type(
    reader: &mut Reader<'_>,
) -> Result<StructuralFieldType, CodecError> {
    Ok(match reader.u8()? {
        1 => StructuralFieldType::Scalar(Scalar::read(reader)?),
        2 => StructuralFieldType::Structural(Id::read(reader)?),
        3 => StructuralFieldType::Erased {
            type_identity: TerminalIdentityIndex(reader.u32()?),
            scalar: Optional::<Scalar>::read(reader)?,
        },
        4 => StructuralFieldType::IeeeFloat(FloatFormatField::read(reader)?),
        5 => {
            let carrier = Carrier::read(reader)?;
            let bits = reader.u8()?;
            if bits == 0 {
                StructuralFieldType::ByteSequence(carrier)
            } else {
                let predicates = ByteSequencePredicateSet::from_bits(bits)
                    .ok_or(CodecError::InvalidTag("ByteSequencePredicateSet", bits))?;
                StructuralFieldType::PredicateByteSequence {
                    carrier,
                    predicates,
                }
            }
        }
        6 => StructuralFieldType::BoundedInteger(std::sync::Arc::new(BoundedInt::read(reader)?)),
        8 => StructuralFieldType::Atomic(Scalar::read(reader)?),
        9 => StructuralFieldType::RefinedScalar(std::sync::Arc::new(
            ScalarRefinement::new(Scalar::read(reader)?, Proposition::read(reader)?).map_err(
                |_| {
                    CodecError::MalformedStructuralFoundation(
                        "scalar field predicate is not closed and carrier-typed",
                    )
                },
            )?,
        )),
        10 => StructuralFieldType::AtomicBoundedInteger(std::sync::Arc::new(BoundedInt::read(
            reader,
        )?)),
        tag => return Err(CodecError::InvalidTag("StructuralFieldType", tag)),
    })
}

#[cfg(test)]
mod reference_path_wire_tests {
    use super::super::scalar_term_wire::{decode_scalar_term, encode_scalar_term};
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment, PlaceId, ScalarReadProjection, ScalarTerm, ScalarType,
        StructuralFieldId,
    };

    use super::*;

    #[test]
    fn referent_paths_round_trip_in_both_canonical_tag_spaces() {
        let root = PlaceId::new(1).unwrap();
        let field = StructuralFieldId::new(2).unwrap();
        let path = vec![
            CanonicalStructuralPathSegment::Referent,
            CanonicalStructuralPathSegment::Field(field),
        ];
        let mut writer = Writer::default();
        encode_canonical_structural_field(&mut writer, root, &path, "test reference path").unwrap();
        let bytes = writer.finish();
        let mut reader = Reader::new(&bytes);
        assert_eq!(
            decode_canonical_structural_field(&mut reader).unwrap(),
            (root, path.clone())
        );
        assert_eq!(reader.remaining(), 0);
        let term = ScalarTerm::StructuralRead {
            version: semantic_vocabulary::ContentPlaceVersion::Current,
            root,
            path: path.into_iter().map(ScalarReadProjection::from).collect(),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        };
        let mut writer = Writer::default();
        encode_scalar_term(&mut writer, &term).unwrap();
        let bytes = writer.finish();
        let mut reader = Reader::new(&bytes);
        assert_eq!(decode_scalar_term(&mut reader).unwrap(), term);
        assert_eq!(reader.remaining(), 0);
    }

    #[test]
    fn collapsed_field_types_round_trip_and_retire_legacy_tags() {
        let carrier = ByteSequenceCarrier::BoundedOwned { capacity: 16 };
        let predicates = ByteSequencePredicateSet::from_bits(1).unwrap();
        for field_type in [
            StructuralFieldType::Erased {
                type_identity: TerminalIdentityIndex(4),
                scalar: None,
            },
            StructuralFieldType::Erased {
                type_identity: TerminalIdentityIndex(4),
                scalar: Some(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            },
            StructuralFieldType::ByteSequence(carrier),
            StructuralFieldType::PredicateByteSequence {
                carrier,
                predicates,
            },
        ] {
            let mut writer = Writer::default();
            encode_structural_field_type(&mut writer, &field_type).unwrap();
            let bytes = writer.finish();
            let mut reader = Reader::new(&bytes);
            assert_eq!(
                decode_structural_field_type(&mut reader).unwrap(),
                field_type
            );
            assert_eq!(reader.remaining(), 0);
        }
        for retired_tag in [7u8, 11] {
            assert_eq!(
                decode_structural_field_type(&mut Reader::new(&[retired_tag])),
                Err(CodecError::InvalidTag("StructuralFieldType", retired_tag))
            );
        }
    }
}
