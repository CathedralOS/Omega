// Encodes and decodes `StructuralTypeDeclaration` records, shape tags, authored record/field
// storage geometry, and `requires` clauses.

use semantic_vocabulary::{
    AuthoredBitFragment, AuthoredBitFragments, AuthoredFieldStorage, AuthoredRecordStorage,
};
use terminal_psi::{
    ArrayExtent, LayoutApplicationId, NominalCleanupSelection, NominalDeclarationIdentity,
    StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralRecordStorage,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
};

use super::CodecError;
use super::structural_field_wire::{
    Carrier, decode_structural_field, decode_structural_field_type, encode_structural_field,
    encode_structural_field_type,
};
use super::wire::{Reader, Writer};
use super::wire_fields::{
    Access, Field, Flag, Id, Index, List, Multiplicity, Optional, Proposition, Scalar, U64,
    delegated_fields, wire_record,
};
use crate::sections::semantic_module::wire::bounded_count;

/// A record keeps its invariant regardless of how its fields are laid
/// out. Its existing requires wrapper encloses the ordinary storage shape;
/// declarations without clauses keep their original shape encoding.
// @Volatile: Shape tags (1..=24, with intentional gaps) and the `RECORD_WITH_REQUIRES`
// prefix wrapper are fixed by `encoding.md` and `spec_tag_tables`.
const RECORD_WITH_REQUIRES: u8 = 17;
const SUM_WITH_REQUIRES: u8 = 18;
const TARGET_SUM: u8 = 22;
const TARGET_SUM_WITH_REQUIRES: u8 = 23;
const FINITE_FAMILY: u8 = 24;

delegated_fields! {
    FieldDecl: StructuralFieldDeclaration => encode_structural_field, decode_structural_field;
}

wire_record! {
    RecordGeometry: AuthoredRecordStorage { byte_size: U64, byte_alignment: U64 }
    BitFragment: AuthoredBitFragment {
        container_byte_offset: U64,
        container_width_bits: U64,
        destination_lsb: U64,
        source_lsb: U64,
        width: U64,
    }
    CaseDecl: StructuralCaseDeclaration {
        declaration_identity: Index,
        id: Id,
        identity: Index,
        fields: List<FieldDecl>,
    }
}

struct NominalCleanup;
impl Field<NominalCleanupSelection> for NominalCleanup {
    fn write(writer: &mut Writer, value: &NominalCleanupSelection) -> Result<(), CodecError> {
        writer.u32(value.declaration.identity().0);
        Optional::<Id>::write(writer, &value.cleanup_machine)?;
        List::<Id>::write(writer, &value.authorized_consumers)?;
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<NominalCleanupSelection, CodecError> {
        Ok(NominalCleanupSelection {
            declaration: NominalDeclarationIdentity::new(TerminalIdentityIndex(reader.u32()?)),
            cleanup_machine: Optional::<Id>::read(reader)?,
            authorized_consumers: List::<Id>::read(reader)?,
        })
    }
}

fn decode_authored_record_fields(
    reader: &mut Reader<'_>,
) -> Result<(AuthoredRecordStorage, Vec<StructuralFieldDeclaration>), CodecError> {
    let geometry = RecordGeometry::read(reader)?;
    let mut fields = List::<FieldDecl>::read(reader)?;
    for field in &mut fields {
        field.storage = decode_authored_field_storage(reader)?;
    }
    Ok((geometry, fields))
}

fn validate_encodable_shape(declaration: &StructuralTypeDeclaration) -> Result<(), CodecError> {
    match &declaration.shape {
        StructuralTypeShape::TypeParameter => {
            return Err(CodecError::MalformedStructuralFoundation(
                "an open type parameter cannot be serialized as executable storage",
            ));
        }
        StructuralTypeShape::Opaque | StructuralTypeShape::BorrowingOpaque { .. } => {
            if declaration.quotient_carrier.is_some()
                || declaration.scalar_restriction.is_some()
                || !declaration.requires.is_empty()
            {
                return Err(CodecError::MalformedStructuralFoundation(
                    "opaque data cannot supply a visible carrier or authored value predicate",
                ));
            }
        }
        StructuralTypeShape::AtomicCell(cell) => {
            if !cell.is_supported() || declaration.scalar_restriction.is_some() {
                return Err(CodecError::MalformedStructuralFoundation(
                    "atomic storage has an invalid resident contract",
                ));
            }
        }
        StructuralTypeShape::FixedArray {
            length: ArrayExtent::Parameter { .. },
            ..
        } => {
            return Err(CodecError::MalformedStructuralFoundation(
                "an array extent is still a rigid const input",
            ));
        }
        StructuralTypeShape::TargetSum { storage, .. }
            if !matches!(storage, terminal_psi::StructuralSumStorage::Target(_)) =>
        {
            return Err(CodecError::MalformedStructuralFoundation(
                "resolved sum storage cannot replace its target policy application",
            ));
        }
        StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. } => {}
    }
    if !declaration.requires.is_empty()
        && !matches!(
            declaration.shape,
            StructuralTypeShape::Record { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::TargetSum { .. }
        )
    {
        return Err(CodecError::MalformedStructuralFoundation(
            "only a record or a sum declares requires clauses",
        ));
    }
    Ok(())
}

pub(crate) fn encode_structural_type(
    writer: &mut Writer,
    declaration: &StructuralTypeDeclaration,
) -> Result<(), CodecError> {
    validate_encodable_shape(declaration)?;
    Optional::<Id>::write(writer, &declaration.quotient_carrier)?;
    Id::write(writer, &declaration.id)?;
    Index::write(writer, &declaration.identity)?;
    Index::write(writer, &declaration.declaration_identity)?;
    Flag::write(writer, &declaration.owns_linear_claim)?;
    Flag::write(writer, &declaration.no_code_affine_cleanup)?;
    Flag::write(writer, &declaration.descriptor_cleanup)?;
    Flag::write(writer, &declaration.has_erased_lifetimes)?;
    Multiplicity::write(writer, &declaration.multiplicity)?;
    Optional::<NominalCleanup>::write(writer, &declaration.nominal_cleanup)?;
    match &declaration.shape {
        StructuralTypeShape::TypeParameter => unreachable!("validated above"),
        StructuralTypeShape::Opaque => writer.u8(19),
        StructuralTypeShape::BorrowingOpaque { lifetime_count } => {
            writer.u8(21);
            writer.u32(lifetime_count.get());
        }
        StructuralTypeShape::Reference { referent, access } => {
            writer.u8(7);
            Id::write(writer, referent)?;
            Access::write(writer, access)?;
        }
        StructuralTypeShape::PrimitiveScalar(scalar_type) => {
            writer.u8(if declaration.scalar_restriction.is_some() {
                12
            } else {
                6
            });
            Scalar::write(writer, scalar_type)?;
            if let Some(restriction) = &declaration.scalar_restriction {
                encode_structural_field_type(writer, restriction)?;
            }
        }
        StructuralTypeShape::AtomicCell(cell) => {
            writer.u8(16);
            encode_structural_field_type(writer, &(*cell).into())?;
        }
        StructuralTypeShape::ByteSequence(carrier) => {
            writer.u8(4);
            Carrier::write(writer, carrier)?;
        }
        StructuralTypeShape::ElementView { element, access } => {
            writer.u8(8);
            Id::write(writer, element)?;
            Optional::<Access>::write(writer, access)?;
        }
        StructuralTypeShape::Record { fields, storage } => {
            if !declaration.requires.is_empty() {
                writer.u8(RECORD_WITH_REQUIRES);
            }
            writer.u8(match storage {
                StructuralRecordStorage::Packed => 1,
                StructuralRecordStorage::FiniteFamily => FINITE_FAMILY,
                StructuralRecordStorage::Authored(_) => 10,
                StructuralRecordStorage::TargetLayout(_) => 13,
                StructuralRecordStorage::AccessView(_) => 14,
                StructuralRecordStorage::Accessor(_) => 15,
            });
            let has_authored_fields = match storage {
                StructuralRecordStorage::TargetLayout(application) => {
                    writer.u32(application.0);
                    false
                }
                StructuralRecordStorage::Authored(geometry)
                | StructuralRecordStorage::AccessView(geometry)
                | StructuralRecordStorage::Accessor(geometry) => {
                    RecordGeometry::write(writer, geometry)?;
                    true
                }
                StructuralRecordStorage::Packed | StructuralRecordStorage::FiniteFamily => false,
            };
            writer.counted("structural fields", fields, encode_structural_field)?;
            if has_authored_fields {
                for field in fields {
                    encode_authored_field_storage(writer, field.storage.as_ref())?;
                }
            }
        }
        StructuralTypeShape::FixedArray { element, length } => {
            writer.u8(2);
            Id::write(writer, element)?;
            match length {
                ArrayExtent::Parameter { .. } => unreachable!("validated above"),
                ArrayExtent::Literal(length) => {
                    writer.u8(0);
                    writer.u64(*length);
                }
                ArrayExtent::Application(application) => {
                    writer.u8(1);
                    writer.id(*application);
                }
            }
        }
        StructuralTypeShape::Sum { cases } => {
            writer.u8(if declaration.requires.is_empty() {
                3
            } else {
                SUM_WITH_REQUIRES
            });
            List::<CaseDecl>::write(writer, cases)?;
        }
        StructuralTypeShape::TargetSum {
            storage,
            fields,
            cases,
        } => {
            let terminal_psi::StructuralSumStorage::Target(application) = storage else {
                unreachable!("validated above");
            };
            writer.u8(if declaration.requires.is_empty() {
                TARGET_SUM
            } else {
                TARGET_SUM_WITH_REQUIRES
            });
            writer.u32(application.0);
            List::<FieldDecl>::write(writer, fields)?;
            List::<CaseDecl>::write(writer, cases)?;
        }
        StructuralTypeShape::Mixed { fields, cases } => {
            writer.u8(5);
            List::<FieldDecl>::write(writer, fields)?;
            List::<CaseDecl>::write(writer, cases)?;
        }
    }
    if !declaration.requires.is_empty() {
        List::<Proposition>::write(writer, &declaration.requires)?;
    }
    Ok(())
}

pub(crate) fn decode_structural_type(
    reader: &mut Reader<'_>,
) -> Result<StructuralTypeDeclaration, CodecError> {
    let quotient_carrier = Optional::<Id>::read(reader)?;
    let id = Id::read(reader)?;
    let identity = Index::read(reader)?;
    let declaration_identity = Index::read(reader)?;
    let owns_linear_claim = Flag::read(reader)?;
    let no_code_affine_cleanup = Flag::read(reader)?;
    let descriptor_cleanup = Flag::read(reader)?;
    let has_erased_lifetimes = Flag::read(reader)?;
    let multiplicity = Multiplicity::read(reader)?;
    let nominal_cleanup = Optional::<NominalCleanup>::read(reader)?;
    let mut scalar_restriction = None;
    let tag = reader.u8()?;
    let declares_requires = matches!(
        tag,
        RECORD_WITH_REQUIRES | SUM_WITH_REQUIRES | TARGET_SUM_WITH_REQUIRES
    );
    let shape_tag = if tag == RECORD_WITH_REQUIRES {
        let storage_tag = reader.u8()?;
        if !matches!(storage_tag, 1 | 10 | 13 | 14 | 15) {
            return Err(CodecError::MalformedStructuralFoundation(
                "record requires wrapper must contain an ordinary record storage shape",
            ));
        }
        storage_tag
    } else {
        tag
    };
    let shape = match shape_tag {
        FINITE_FAMILY => StructuralTypeShape::Record {
            storage: StructuralRecordStorage::FiniteFamily,
            fields: List::<FieldDecl>::read(reader)?,
        },
        1 => StructuralTypeShape::Record {
            storage: StructuralRecordStorage::Packed,
            fields: List::<FieldDecl>::read(reader)?,
        },
        2 => StructuralTypeShape::FixedArray {
            element: Id::read(reader)?,
            length: match reader.u8()? {
                0 => ArrayExtent::Literal(reader.u64()?),
                1 => ArrayExtent::Application(Id::read(reader)?),
                tag => return Err(CodecError::InvalidTag("ArrayExtent", tag)),
            },
        },
        TARGET_SUM | TARGET_SUM_WITH_REQUIRES => StructuralTypeShape::TargetSum {
            storage: terminal_psi::StructuralSumStorage::Target(LayoutApplicationId(reader.u32()?)),
            fields: List::<FieldDecl>::read(reader)?,
            cases: List::<CaseDecl>::read(reader)?,
        },
        3 | SUM_WITH_REQUIRES => StructuralTypeShape::Sum {
            cases: List::<CaseDecl>::read(reader)?,
        },
        4 => StructuralTypeShape::ByteSequence(Carrier::read(reader)?),
        5 => StructuralTypeShape::Mixed {
            fields: List::<FieldDecl>::read(reader)?,
            cases: List::<CaseDecl>::read(reader)?,
        },
        6 => StructuralTypeShape::PrimitiveScalar(Scalar::read(reader)?),
        7 => StructuralTypeShape::Reference {
            referent: Id::read(reader)?,
            access: Access::read(reader)?,
        },
        8 => StructuralTypeShape::ElementView {
            element: Id::read(reader)?,
            access: Optional::<Access>::read(reader)?,
        },
        tag @ (10 | 14 | 15) => {
            let (geometry, fields) = decode_authored_record_fields(reader)?;
            let storage = match tag {
                10 => StructuralRecordStorage::Authored(geometry),
                14 => StructuralRecordStorage::AccessView(geometry),
                _ => StructuralRecordStorage::Accessor(geometry),
            };
            StructuralTypeShape::Record { fields, storage }
        }
        12 => {
            let carrier = Scalar::read(reader)?;
            scalar_restriction = Some(decode_structural_field_type(reader)?);
            StructuralTypeShape::PrimitiveScalar(carrier)
        }
        13 => StructuralTypeShape::Record {
            storage: StructuralRecordStorage::TargetLayout(LayoutApplicationId(reader.u32()?)),
            fields: List::<FieldDecl>::read(reader)?,
        },
        16 => StructuralTypeShape::AtomicCell(
            decode_structural_field_type(reader)?
                .atomic_cell_type()
                .ok_or(CodecError::MalformedStructuralFoundation(
                    "atomic storage has an invalid resident contract",
                ))?,
        ),
        19 => StructuralTypeShape::Opaque,
        21 => StructuralTypeShape::BorrowingOpaque {
            lifetime_count: std::num::NonZeroU32::new(reader.u32()?).ok_or(
                CodecError::MalformedStructuralFoundation(
                    "an opaque borrower has no lifetime parameters",
                ),
            )?,
        },
        tag => return Err(CodecError::InvalidTag("StructuralTypeShape", tag)),
    };
    let requires = if declares_requires {
        let requires = List::<Proposition>::read(reader)?;
        if requires.is_empty() {
            // The tags without clauses already say "none"; a second
            // spelling of no clauses would give one declaration two
            // encodings.
            return Err(CodecError::MalformedStructuralFoundation(
                "a declaration tagged with requires clauses declares none",
            ));
        }
        requires
    } else {
        Vec::new()
    };
    Ok(StructuralTypeDeclaration {
        declaration_identity,
        requires,
        quotient_carrier,
        owns_linear_claim,
        no_code_affine_cleanup,
        multiplicity,
        descriptor_cleanup,
        has_erased_lifetimes,
        nominal_cleanup,
        scalar_restriction,
        id,
        identity,
        shape,
    })
}

pub(crate) fn encode_authored_field_storage(
    writer: &mut Writer,
    storage: Option<&AuthoredFieldStorage>,
) -> Result<(), CodecError> {
    match storage {
        None => writer.u8(0),
        Some(AuthoredFieldStorage::Scalar {
            byte_offset,
            stored_scalar,
        }) => {
            writer.u8(if stored_scalar.is_some() { 2 } else { 1 });
            writer.u64(*byte_offset);
            if let Some(scalar) = stored_scalar {
                Scalar::write(writer, scalar)?;
            }
        }
        Some(AuthoredFieldStorage::Repeated {
            byte_offset,
            element_stride,
        }) => {
            writer.u8(3);
            writer.u64(*byte_offset);
            writer.u64(*element_stride);
        }
        Some(AuthoredFieldStorage::Direct { byte_offset }) => {
            writer.u8(4);
            writer.u64(*byte_offset);
        }
        Some(AuthoredFieldStorage::Fragmented(recipe)) => {
            writer.u8(6);
            writer.counted(
                "authored bit fragments",
                recipe.fragments(),
                BitFragment::write,
            )?;
        }
    }
    Ok(())
}

pub(crate) fn decode_authored_field_storage(
    reader: &mut Reader<'_>,
) -> Result<Option<AuthoredFieldStorage>, CodecError> {
    Ok(match reader.u8()? {
        0 => None,
        1 => Some(AuthoredFieldStorage::Scalar {
            byte_offset: reader.u64()?,
            stored_scalar: None,
        }),
        2 => Some(AuthoredFieldStorage::Scalar {
            byte_offset: reader.u64()?,
            stored_scalar: Some(Scalar::read(reader)?),
        }),
        3 => Some(AuthoredFieldStorage::Repeated {
            byte_offset: reader.u64()?,
            element_stride: reader.u64()?,
        }),
        4 => Some(AuthoredFieldStorage::Direct {
            byte_offset: reader.u64()?,
        }),
        6 => {
            // Each `BitFragment` is five `u64` fields (40 bytes); bound the count before
            // allocating and reject an empty fragment list.
            let count = bounded_count(reader, 40).map_err(|_| {
                CodecError::MalformedStructuralFoundation(
                    "fragmented field requires a complete recipe",
                )
            })?;
            if count == 0 {
                return Err(CodecError::MalformedStructuralFoundation(
                    "fragmented field requires a complete recipe",
                ));
            }
            let mut fragments = Vec::with_capacity(count);
            for _ in 0..count {
                fragments.push(BitFragment::read(reader)?);
            }
            Some(AuthoredFieldStorage::Fragmented(AuthoredBitFragments::new(
                fragments,
            )))
        }
        tag => return Err(CodecError::InvalidTag("AuthoredFieldStorage", tag)),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        AuthoredFieldStorage, AuthoredRecordStorage, IntegerSign, IntegerType, ScalarType,
        StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{BindingRelevance, StructuralFieldDeclaration, StructuralFieldType};

    fn invariant_record(storage: StructuralRecordStorage) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: vec![
                semantic_vocabulary::Proposition::Truth,
                semantic_vocabulary::Proposition::Falsehood,
            ],
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            id: StructuralTypeId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            shape: StructuralTypeShape::Record {
                storage,
                fields: Vec::new(),
            },
        }
    }

    fn shape_offset(bytes: &[u8]) -> usize {
        let mut reader = Reader::new(bytes);
        assert!(!reader.boolean().unwrap());
        let _: StructuralTypeId = reader.id("StructuralTypeId").unwrap();
        reader.u32().unwrap();
        reader.u32().unwrap();
        for _ in 0..4 {
            reader.boolean().unwrap();
        }
        super::super::structural_result_wire::decode_multiplicity(&mut reader).unwrap();
        reader.boolean().unwrap();
        bytes.len() - reader.remaining()
    }

    #[test]
    fn selected_cleanup_retains_exact_declaration_and_application() {
        let mut encodings = Vec::new();
        for selected in [
            None,
            Some((2, Some(3), vec![3])),
            Some((4, Some(3), vec![3, 7])),
            Some((2, None, vec![5])),
        ] {
            let mut declaration = invariant_record(StructuralRecordStorage::Packed);
            declaration.nominal_cleanup = selected.map(|(identity, machine, consumers)| {
                terminal_psi::NominalCleanupSelection {
                    declaration: terminal_psi::NominalDeclarationIdentity::new(
                        TerminalIdentityIndex(identity),
                    ),
                    cleanup_machine: machine
                        .map(|id| semantic_vocabulary::MachineId::new(id).unwrap()),
                    authorized_consumers: consumers
                        .into_iter()
                        .map(|id| semantic_vocabulary::MachineId::new(id).unwrap())
                        .collect(),
                }
            });
            let mut writer = Writer::default();
            encode_structural_type(&mut writer, &declaration).unwrap();
            let bytes = writer.finish();
            let mut reader = Reader::new(&bytes);
            assert_eq!(decode_structural_type(&mut reader).unwrap(), declaration);
            assert_eq!(reader.remaining(), 0);
            assert!(!encodings.contains(&bytes));
            encodings.push(bytes);
        }
    }

    #[test]
    fn record_requires_preserve_the_storage_shape_and_ordered_clauses() {
        // Geometry and predicates are independent. Each existing storage
        // shape must keep its clauses in the same authored order.
        let geometry = AuthoredRecordStorage {
            byte_size: 0,
            byte_alignment: 1,
        };
        for storage in [
            StructuralRecordStorage::Packed,
            StructuralRecordStorage::Authored(geometry),
            StructuralRecordStorage::TargetLayout(LayoutApplicationId(1)),
            StructuralRecordStorage::AccessView(geometry),
            StructuralRecordStorage::Accessor(geometry),
        ] {
            let declaration = invariant_record(storage);
            let mut writer = Writer::default();
            encode_structural_type(&mut writer, &declaration).unwrap();
            let wrapped = writer.finish();
            let offset = shape_offset(&wrapped);
            assert_eq!(wrapped[offset], RECORD_WITH_REQUIRES);
            let mut reader = Reader::new(&wrapped);
            assert_eq!(decode_structural_type(&mut reader).unwrap(), declaration);
            assert_eq!(reader.remaining(), 0);

            let mut plain = declaration;
            plain.requires.clear();
            let mut writer = Writer::default();
            encode_structural_type(&mut writer, &plain).unwrap();
            let ordinary = writer.finish();
            assert_eq!(wrapped[..offset], ordinary[..offset]);
            assert_eq!(wrapped[offset + 1..ordinary.len() + 1], ordinary[offset..]);
        }

        let mut sum = invariant_record(StructuralRecordStorage::Packed);
        sum.declaration_identity = TerminalIdentityIndex(17);
        sum.shape = StructuralTypeShape::Sum {
            cases: vec![terminal_psi::StructuralCaseDeclaration {
                declaration_identity: TerminalIdentityIndex(18),
                id: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                identity: TerminalIdentityIndex(2),
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: TerminalIdentityIndex(19),
                    inline_carrier: None,
                    id: StructuralFieldId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(3),
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Scalar(ScalarType::Boolean),
                    storage: None,
                }],
            }],
        };
        let mut writer = Writer::default();
        encode_structural_type(&mut writer, &sum).unwrap();
        let bytes = writer.finish();
        assert_eq!(bytes[shape_offset(&bytes)], SUM_WITH_REQUIRES);
        let mut reader = Reader::new(&bytes);
        assert_eq!(decode_structural_type(&mut reader).unwrap(), sum);
        assert_eq!(reader.remaining(), 0);
    }

    #[test]
    fn record_requires_refuse_nonrecords_empty_clauses_and_truncation() {
        let declaration = invariant_record(StructuralRecordStorage::Packed);
        let mut writer = Writer::default();
        encode_structural_type(&mut writer, &declaration).unwrap();
        let bytes = writer.finish();
        let offset = shape_offset(&bytes);
        for tag in [RECORD_WITH_REQUIRES, SUM_WITH_REQUIRES, 2, 6, 19] {
            let mut wrong = bytes.clone();
            wrong[offset + 1] = tag;
            assert_eq!(
                decode_structural_type(&mut Reader::new(&wrong)),
                Err(CodecError::MalformedStructuralFoundation(
                    "record requires wrapper must contain an ordinary record storage shape"
                ))
            );
        }
        for length in [offset, offset + 1, bytes.len() - 1] {
            assert!(decode_structural_type(&mut Reader::new(&bytes[..length])).is_err());
        }
        let mut plain = declaration;
        plain.requires.clear();
        let mut writer = Writer::default();
        encode_structural_type(&mut writer, &plain).unwrap();
        let mut empty = writer.finish();
        empty.insert(offset, RECORD_WITH_REQUIRES);
        let mut writer = Writer::default();
        writer.len("test empty clauses", 0).unwrap();
        empty.extend(writer.finish());
        assert_eq!(
            decode_structural_type(&mut Reader::new(&empty)),
            Err(CodecError::MalformedStructuralFoundation(
                "a declaration tagged with requires clauses declares none"
            ))
        );
    }

    #[test]
    fn declared_multiplicity_round_trips_and_rejects_unknown_tags() {
        let mut encodings = Vec::new();
        for multiplicity in [
            terminal_psi::StructuralMultiplicity::Unrestricted,
            terminal_psi::StructuralMultiplicity::Affine,
            terminal_psi::StructuralMultiplicity::Linear,
        ] {
            let declaration = StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                quotient_carrier: None,
                owns_linear_claim: false,
                no_code_affine_cleanup: false,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                multiplicity,
                scalar_restriction: None,
                id: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
                identity: terminal_psi::TerminalIdentityIndex(1),
                shape: StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
            };
            let mut writer = Writer::default();
            encode_structural_type(&mut writer, &declaration).unwrap();
            let bytes = writer.finish();
            let mut reader = Reader::new(&bytes);
            assert_eq!(decode_structural_type(&mut reader).unwrap(), declaration);
            assert_eq!(reader.remaining(), 0);
            assert!(!encodings.contains(&bytes));
            let position = shape_offset(&bytes) - 2;
            for tag in [0, 4, 255] {
                let mut invalid = bytes.clone();
                invalid[position] = tag;
                assert!(matches!(decode_structural_type(&mut Reader::new(&invalid)),
                    Err(CodecError::InvalidTag("StructuralMultiplicity", found)) if found==tag));
            }
            encodings.push(bytes);
        }
        let mut old = super::super::MAGIC.to_vec();
        old.extend_from_slice(&183_u16.to_le_bytes());
        assert!(matches!(
            super::super::decode_module(&old),
            Err(CodecError::UnsupportedFormatMarker(183))
        ));
    }

    #[test]
    fn declaration_owned_linearity_round_trips_and_changes_bytes() {
        let mut encodings = Vec::new();
        for owns_linear_claim in [false, true] {
            let declaration = StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                quotient_carrier: None,
                owns_linear_claim,
                no_code_affine_cleanup: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Linear,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                id: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
                identity: terminal_psi::TerminalIdentityIndex(1),
                shape: StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
            };
            let mut writer = Writer::default();
            encode_structural_type(&mut writer, &declaration).unwrap();
            let bytes = writer.finish();
            let mut reader = Reader::new(&bytes);
            assert_eq!(decode_structural_type(&mut reader).unwrap(), declaration);
            assert_eq!(reader.remaining(), 0);
            assert!(!encodings.contains(&bytes));
            encodings.push(bytes);
        }
    }

    #[test]
    fn declaration_owned_linearity_rejects_the_previous_module_schema() {
        let mut bytes = super::super::MAGIC.to_vec();
        bytes.extend_from_slice(&167_u16.to_le_bytes());
        assert!(matches!(
            super::super::decode_module(&bytes),
            Err(CodecError::UnsupportedFormatMarker(167))
        ));
    }

    #[test]
    fn authored_record_geometry_round_trips_without_widening_its_scalar() {
        let stored =
            ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 8).expect("signed byte"));
        let declaration = StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            id: StructuralTypeId::new(1).expect("record identity"),
            identity: terminal_psi::TerminalIdentityIndex(15),
            shape: StructuralTypeShape::Record {
                storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                    byte_size: 1,
                    byte_alignment: 1,
                }),
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: StructuralFieldId::new(1).expect("field identity"),
                    identity: terminal_psi::TerminalIdentityIndex(16),
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                        IntegerType::new(IntegerSign::Signed, 64).expect("logical integer"),
                    )),
                    storage: Some(AuthoredFieldStorage::Scalar {
                        byte_offset: 0,
                        stored_scalar: Some(stored),
                    }),
                }],
            },
        };
        let mut writer = Writer::default();
        encode_structural_type(&mut writer, &declaration).expect("encode record");
        let bytes = writer.finish();
        let mut reader = Reader::new(&bytes);
        assert_eq!(
            decode_structural_type(&mut reader).expect("decode record"),
            declaration
        );
        assert_eq!(reader.remaining(), 0);
    }

    #[test]
    fn authored_field_wire_preserves_absence_stride_and_fragmentation() {
        for storage in [
            None,
            Some(semantic_vocabulary::AuthoredFieldStorage::Repeated {
                byte_offset: 3,
                element_stride: 5,
            }),
            Some(semantic_vocabulary::AuthoredFieldStorage::Direct { byte_offset: 7 }),
            Some(semantic_vocabulary::AuthoredFieldStorage::Fragmented(
                semantic_vocabulary::AuthoredBitFragments::new([
                    semantic_vocabulary::AuthoredBitFragment {
                        container_byte_offset: 7,
                        container_width_bits: 16,
                        destination_lsb: 4,
                        source_lsb: 0,
                        width: 3,
                    },
                    semantic_vocabulary::AuthoredBitFragment {
                        container_byte_offset: 9,
                        container_width_bits: 8,
                        destination_lsb: 1,
                        source_lsb: 3,
                        width: 2,
                    },
                ]),
            )),
        ] {
            let mut writer = Writer::default();
            encode_authored_field_storage(&mut writer, storage.as_ref())
                .expect("encode field geometry");
            let bytes = writer.finish();
            let mut reader = Reader::new(&bytes);
            assert_eq!(
                decode_authored_field_storage(&mut reader).expect("decode field geometry"),
                storage
            );
            assert_eq!(reader.remaining(), 0);
        }
    }
}
