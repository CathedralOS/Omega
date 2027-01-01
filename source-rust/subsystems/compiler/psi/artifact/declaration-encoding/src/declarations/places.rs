// Wire codecs for structural place kinds and the four structural path flavors
// (operand, reference-origin, qualification, and declared-lifetime paths).

use crate::{
    CodecError,
    terms::scalar_types::{decode_scalar_type, encode_scalar_type},
    wire::{Reader, Writer, decode_counted},
};
use semantic_vocabulary::StructuralPlaceKind;
use terminal_psi::{StructuralPathSegment, TerminalIdentityIndex};
pub fn encode_structural_path(
    writer: &mut Writer,
    label: &'static str,
    path: &[StructuralPathSegment],
) -> Result<(), CodecError> {
    require_operand_path(path)?;
    encode_projection_path(writer, label, path)
}

#[inline]
fn encode_projection_path(
    writer: &mut Writer,
    label: &'static str,
    path: &[StructuralPathSegment],
) -> Result<(), CodecError> {
    if path.is_empty() {
        writer.u32(0);
        return Ok(());
    }
    writer.reserve(4usize.saturating_add(path.len().saturating_mul(5)));
    writer.len(label, path.len())?;
    for segment in path {
        match segment {
            StructuralPathSegment::Field(field) => {
                let raw = field.0.to_le_bytes();
                writer.bytes(&[
                    terminal_psi::structural_path_encoding::SegmentTag::Field as u8,
                    raw[0],
                    raw[1],
                    raw[2],
                    raw[3],
                ]);
            }
            StructuralPathSegment::Referent => {
                writer.u8(terminal_psi::structural_path_encoding::SegmentTag::Referent as u8);
            }
            StructuralPathSegment::AllElements => {
                writer.u8(terminal_psi::structural_path_encoding::SegmentTag::AllElements as u8);
            }
            StructuralPathSegment::Case(_)
            | StructuralPathSegment::FixedIndex(_)
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RuntimeIndex { .. }
            | StructuralPathSegment::RepresentationView { .. } => {
                encode_projection(writer, segment)?
            }
        }
    }
    Ok(())
}

pub fn encode_reference_origin_path(
    writer: &mut Writer,
    label: &'static str,
    path: &[terminal_psi::ReferenceOriginProjection],
) -> Result<(), CodecError> {
    writer.reserve(4usize.saturating_add(path.len()));
    writer.len(label, path.len())?;
    for projection in path {
        match projection {
            terminal_psi::ReferenceOriginProjection::Exact(segment) => {
                // `AllElements` (tag 10) is a qualification wildcard, not a concrete reference origin.
                if matches!(segment, StructuralPathSegment::AllElements) {
                    return crate::malformed("qualification wildcard is not a reference origin");
                }
                encode_projection(writer, segment)?
            }
            // Tag 9 sits outside `SegmentTag`'s exact-segment range to mark an element projection.
            terminal_psi::ReferenceOriginProjection::Element => writer.u8(9),
        }
    }
    Ok(())
}

fn encode_projection(
    writer: &mut Writer,
    segment: &StructuralPathSegment,
) -> Result<(), CodecError> {
    if writer.has_id_widths() {
        use terminal_psi::structural_path_encoding::SegmentTag as Tag;
        match segment {
            StructuralPathSegment::RuntimeIndex { index, obligation } => {
                writer.u8(Tag::RuntimeIndex as u8);
                writer.id(*index);
                writer.id(*obligation);
                return Ok(());
            }
            StructuralPathSegment::Case(case) => {
                writer.u8(Tag::Case as u8);
                writer.id(*case);
                return Ok(());
            }
            StructuralPathSegment::RepresentationView {
                structural_type,
                stored_scalar,
            } => {
                writer.u8(Tag::RepresentationView as u8);
                writer.id(*structural_type);
                writer.boolean(stored_scalar.is_some());
                if let Some(scalar) = stored_scalar {
                    encode_scalar_type(writer, *scalar)?;
                }
                return Ok(());
            }
            StructuralPathSegment::Field(_)
            | StructuralPathSegment::FixedIndex(_)
            | StructuralPathSegment::Referent
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::AllElements => {}
        }
    }
    terminal_psi::structural_path_encoding::try_encode_structural_path_segment(
        writer,
        segment,
        Writer::bytes,
        encode_scalar_type,
    )
}

pub fn encode_structural_place_kind(writer: &mut Writer, kind: StructuralPlaceKind) {
    match kind {
        StructuralPlaceKind::BlockParameter { block, position } => {
            writer.u8(8);
            writer.id(block);
            writer.u32(position);
        }
        StructuralPlaceKind::Parameter { position } => {
            writer.u8(1);
            writer.u32(position);
        }
        StructuralPlaceKind::Result => writer.u8(2),
        StructuralPlaceKind::OperationResult {
            producer,
            structural_type,
        } => {
            writer.u8(6);
            writer.id(producer);
            writer.id(structural_type);
        }
        StructuralPlaceKind::ByteSequenceLiteral {
            declaration_ordinal,
            structural_type,
        } => {
            writer.u8(4);
            writer.u32(declaration_ordinal);
            writer.id(structural_type);
        }
        StructuralPlaceKind::ProviderAttachment {
            attachment,
            field,
            boundary,
        } => {
            writer.u8(5);
            writer.id(attachment);
            writer.id(field);
            writer.id(boundary);
        }
        StructuralPlaceKind::TrivialAffineLocal {
            declaration_ordinal,
            structural_type,
            construction,
        } => {
            writer.u8(3);
            writer.u32(declaration_ordinal);
            writer.id(structural_type);
            writer.boolean(construction.is_some());
            if let Some(construction) = construction {
                writer.id(construction.root_structural_type);
                writer.u64(construction.index);
            }
        }
    }
}

#[inline(always)]
fn is_forbidden_operand_segment(segment: &StructuralPathSegment) -> bool {
    matches!(
        segment,
        StructuralPathSegment::RepresentationView { .. } | StructuralPathSegment::AllElements
    )
}

#[inline(always)]
fn decode_projection_fast(reader: &mut Reader<'_>) -> Result<StructuralPathSegment, CodecError> {
    if let Some(&[tag]) = reader.peek_chunk::<1>() {
        match tag {
            1 => {
                if let Some(chunk) = reader.peek_chunk::<5>() {
                    let index = u32::from_le_bytes([chunk[1], chunk[2], chunk[3], chunk[4]]);
                    reader.skip(5);
                    return Ok(StructuralPathSegment::Field(TerminalIdentityIndex(index)));
                }
            }
            3 => {
                reader.skip(1);
                return Ok(StructuralPathSegment::Referent);
            }
            10 => {
                reader.skip(1);
                return Ok(StructuralPathSegment::AllElements);
            }
            2 => {
                if let Some(chunk) = reader.peek_chunk::<9>() {
                    let index = u64::from_le_bytes([
                        chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
                        chunk[8],
                    ]);
                    reader.skip(9);
                    return Ok(StructuralPathSegment::FixedIndex(index));
                }
            }
            7 if !reader.has_id_widths() => {
                if let Some(chunk) = reader.peek_chunk::<9>() {
                    let raw_case = u64::from_le_bytes([
                        chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
                        chunk[8],
                    ]);
                    if let Some(case_id) = semantic_vocabulary::StructuralCaseId::new(raw_case) {
                        reader.skip(9);
                        return Ok(StructuralPathSegment::Case(case_id));
                    }
                }
            }
            _ => {}
        }
    }
    let tag = reader.u8()?;
    decode_projection(reader, tag)
}

#[inline]
fn decode_path_segments(
    reader: &mut Reader<'_>,
    forbid_view_and_wildcard: bool,
) -> Result<Vec<StructuralPathSegment>, CodecError> {
    if reader.consume_zeros::<4>() {
        return Ok(Vec::new());
    }
    if let Some(prefix) = reader.peek_chunk::<5>()
        && prefix[..4] == [1, 0, 0, 0]
    {
        reader.skip(4);
        let segment = decode_projection_fast(reader)?;
        if forbid_view_and_wildcard && is_forbidden_operand_segment(&segment) {
            return crate::malformed(
                "returned-origin interpretation is not an operand or owned path",
            );
        }
        return Ok(vec![segment]);
    }
    let count = crate::wire::bounded_count(reader, 1)?;
    if count == 0 {
        return Ok(Vec::new());
    }
    let mut path = Vec::new();
    path.try_reserve_exact(count)
        .map_err(|_| CodecError::CollectionTooLong("counted list"))?;
    let mut has_forbidden = false;
    for _ in 0..count {
        let segment = decode_projection_fast(reader)?;
        if forbid_view_and_wildcard {
            has_forbidden |= is_forbidden_operand_segment(&segment);
        }
        path.push(segment);
    }
    if has_forbidden {
        return crate::malformed("returned-origin interpretation is not an operand or owned path");
    }
    Ok(path)
}

#[inline]
pub fn decode_structural_path(
    reader: &mut Reader<'_>,
) -> Result<Vec<StructuralPathSegment>, CodecError> {
    decode_path_segments(reader, true)
}

pub fn decode_reference_origin_path(
    reader: &mut Reader<'_>,
) -> Result<Vec<terminal_psi::ReferenceOriginProjection>, CodecError> {
    decode_counted(reader, |reader| {
        let tag = reader.u8()?;
        if tag == 9 {
            Ok(terminal_psi::ReferenceOriginProjection::Element)
        } else if tag == 10 {
            crate::malformed("qualification wildcard is not a reference origin")
        } else {
            decode_projection(reader, tag).map(terminal_psi::ReferenceOriginProjection::Exact)
        }
    })
}

#[inline]
fn decode_projection(
    reader: &mut Reader<'_>,
    tag: u8,
) -> Result<StructuralPathSegment, CodecError> {
    use terminal_psi::structural_path_encoding::SegmentTag as Tag;
    match Tag::from_byte(tag).ok_or(CodecError::InvalidTag("StructuralPathSegment", tag))? {
        Tag::AllElements => Ok(StructuralPathSegment::AllElements),
        Tag::Field => Ok(StructuralPathSegment::Field(TerminalIdentityIndex(
            reader.u32()?,
        ))),
        Tag::FixedIndex => Ok(StructuralPathSegment::FixedIndex(reader.u64()?)),
        Tag::Referent => Ok(StructuralPathSegment::Referent),
        Tag::FixedRange => Ok(StructuralPathSegment::FixedRange {
            start: reader.u64()?,
            end: reader.u64()?,
        }),
        Tag::RuntimeIndex => Ok(StructuralPathSegment::RuntimeIndex {
            index: reader.id("ValueId")?,
            obligation: reader.id("ObligationId")?,
        }),
        Tag::Case => Ok(StructuralPathSegment::Case(reader.id("StructuralCaseId")?)),
        Tag::RepresentationView => Ok(StructuralPathSegment::RepresentationView {
            structural_type: reader.id("StructuralTypeId")?,
            stored_scalar: if reader.boolean()? {
                Some(decode_scalar_type(reader)?)
            } else {
                None
            },
        }),
    }
}

fn require_operand_path(path: &[StructuralPathSegment]) -> Result<(), CodecError> {
    if path.iter().any(is_forbidden_operand_segment) {
        return crate::malformed("returned-origin interpretation is not an operand or owned path");
    }
    Ok(())
}

#[inline]
pub fn decode_structural_place_kind(
    reader: &mut Reader<'_>,
) -> Result<StructuralPlaceKind, CodecError> {
    Ok(match reader.u8()? {
        8 => StructuralPlaceKind::BlockParameter {
            block: reader.id("BlockId")?,
            position: reader.u32()?,
        },
        1 => StructuralPlaceKind::Parameter {
            position: reader.u32()?,
        },
        2 => StructuralPlaceKind::Result,
        6 => StructuralPlaceKind::OperationResult {
            producer: reader.id("OperationId")?,
            structural_type: reader.id("StructuralTypeId")?,
        },
        4 => StructuralPlaceKind::ByteSequenceLiteral {
            declaration_ordinal: reader.u32()?,
            structural_type: reader.id("StructuralTypeId")?,
        },
        5 => StructuralPlaceKind::ProviderAttachment {
            attachment: reader.id("StructuralTypeId")?,
            field: reader.id("StructuralFieldId")?,
            boundary: reader.id("BoundaryMachineId")?,
        },
        3 => StructuralPlaceKind::TrivialAffineLocal {
            declaration_ordinal: reader.u32()?,
            structural_type: reader.id("StructuralTypeId")?,
            construction: if reader.boolean()? {
                Some(semantic_vocabulary::AffineConstructionElement {
                    root_structural_type: reader.id("StructuralTypeId")?,
                    index: reader.u64()?,
                })
            } else {
                None
            },
        },
        tag => return Err(CodecError::InvalidTag("StructuralPlaceKind", tag)),
    })
}

#[inline]
fn decode_projection_path(
    reader: &mut Reader<'_>,
) -> Result<Vec<StructuralPathSegment>, CodecError> {
    decode_path_segments(reader, false)
}
pub fn encode_qualification_path(
    writer: &mut Writer,
    path: &[StructuralPathSegment],
) -> Result<(), CodecError> {
    encode_projection_path(writer, "qualification pattern", path)
}

#[inline]
pub fn decode_qualification_path(
    reader: &mut Reader<'_>,
) -> Result<Vec<StructuralPathSegment>, CodecError> {
    decode_projection_path(reader)
}

pub fn encode_declared_lifetime_path(
    writer: &mut Writer,
    path: &[StructuralPathSegment],
) -> Result<(), CodecError> {
    require_declared_lifetime_path(path)?;
    encode_projection_path(writer, "declared lifetime path", path)
}

pub fn decode_declared_lifetime_path(
    reader: &mut Reader<'_>,
) -> Result<Vec<StructuralPathSegment>, CodecError> {
    let path = decode_projection_path(reader)?;
    require_declared_lifetime_path(&path)?;
    Ok(path)
}

fn require_declared_lifetime_path(path: &[StructuralPathSegment]) -> Result<(), CodecError> {
    if !terminal_psi::declared_lifetime_path_is_static(path) {
        return crate::malformed("declared lifetime path is not a static family");
    }
    Ok(())
}

#[cfg(test)]
mod place_kind_wire_tests {
    use super::*;
    use semantic_vocabulary::{AffineConstructionElement, StructuralTypeId};

    #[test]
    fn trivial_affine_local_uses_tag_3_and_retires_tag_7() {
        let structural_type = StructuralTypeId::new(2).unwrap();
        let root_structural_type = StructuralTypeId::new(3).unwrap();
        for construction in [
            None,
            Some(AffineConstructionElement {
                root_structural_type,
                index: 5,
            }),
        ] {
            let kind = StructuralPlaceKind::TrivialAffineLocal {
                declaration_ordinal: 1,
                structural_type,
                construction,
            };
            let mut writer = Writer::default();
            encode_structural_place_kind(&mut writer, kind);
            let bytes = writer.finish();
            assert_eq!(bytes[0], 3);
            let mut reader = Reader::new(&bytes);
            assert_eq!(decode_structural_place_kind(&mut reader).unwrap(), kind);
            assert_eq!(reader.remaining(), 0);
        }
        assert_eq!(
            decode_structural_place_kind(&mut Reader::new(&[7u8])),
            Err(CodecError::InvalidTag("StructuralPlaceKind", 7))
        );
    }
}
