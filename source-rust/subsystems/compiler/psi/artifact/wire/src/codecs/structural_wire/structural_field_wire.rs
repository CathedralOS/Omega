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
    Field, FloatFormatField, Id, Index, Integer, IntegerTypeField, OptionalAccess, OptionalId,
    Proposition, Scalar, U64, wire_enum,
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

// @Volatile: Tags 1..=11 are fixed by `encoding.md`. `Erased` splits across tag 3 (`scalar: None`)
// and tag 11 (`scalar: Some`) so erased fields without a scalar witness keep their original tag 3
// encoding.
pub(crate) fn encode_structural_field_type(
    writer: &mut Writer,
    field_type: &StructuralFieldType,
) -> Result<(), CodecError> {
    match field_type {
        StructuralFieldType::Scalar(s) => {
            writer.u8(1);
            Scalar::write(writer, s)
        }
        StructuralFieldType::Structural(id) => {
            writer.u8(2);
            Id::write(writer, id)
        }
        StructuralFieldType::Erased {
            type_identity,
            scalar: None,
        } => {
            writer.u8(3);
            Index::write(writer, type_identity)
        }
        StructuralFieldType::IeeeFloat(f) => {
            writer.u8(4);
            FloatFormatField::write(writer, f)
        }
        StructuralFieldType::ByteSequence(c) => {
            writer.u8(5);
            Carrier::write(writer, c)
        }
        StructuralFieldType::BoundedInteger(b) => {
            writer.u8(6);
            BoundedInt::write(writer, b)
        }
        StructuralFieldType::PredicateByteSequence {
            carrier,
            predicates,
        } => {
            writer.u8(7);
            Carrier::write(writer, carrier)?;
            writer.u8(predicates.bits());
            Ok(())
        }
        StructuralFieldType::Atomic(s) => {
            writer.u8(8);
            Scalar::write(writer, s)
        }
        StructuralFieldType::RefinedScalar(r) => {
            writer.u8(9);
            Scalar::write(writer, &r.carrier())?;
            Proposition::write(writer, r.predicate())
        }
        StructuralFieldType::AtomicBoundedInteger(b) => {
            writer.u8(10);
            BoundedInt::write(writer, b)
        }
        StructuralFieldType::Erased {
            type_identity,
            scalar: Some(s),
        } => {
            writer.u8(11);
            Index::write(writer, type_identity)?;
            Scalar::write(writer, s)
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
            scalar: None,
        },
        4 => StructuralFieldType::IeeeFloat(FloatFormatField::read(reader)?),
        5 => StructuralFieldType::ByteSequence(Carrier::read(reader)?),
        6 => StructuralFieldType::BoundedInteger(std::sync::Arc::new(BoundedInt::read(reader)?)),
        7 => {
            let carrier = Carrier::read(reader)?;
            let bits = reader.u8()?;
            // Reject an empty predicate bitset here; unpredicated byte sequences must use tag 5.
            let predicates = ByteSequencePredicateSet::from_bits(bits)
                .filter(|predicates| !predicates.is_empty())
                .ok_or(CodecError::InvalidTag("ByteSequencePredicateSet", bits))?;
            StructuralFieldType::PredicateByteSequence {
                carrier,
                predicates,
            }
        }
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
        11 => StructuralFieldType::Erased {
            type_identity: TerminalIdentityIndex(reader.u32()?),
            scalar: Some(Scalar::read(reader)?),
        },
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
}
