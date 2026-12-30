// Shared byte encoding for StructuralPathSegment across Psi and native stages.
//
// Enclosing formats own list framing, scalar-type encoding and which projections
// their context admits. They share segment tags and fixed-width payloads here;
// identity encoders must not invent a second numbering for the same path.

use crate::StructuralPathSegment;
use semantic_vocabulary::ScalarType;

pub use semantic_vocabulary::structural_path_encoding::SegmentTag;

/// Writes one segment without allocating or adding a path-length prefix.
pub fn encode_structural_path_segment<Output>(
    output: &mut Output,
    segment: &StructuralPathSegment,
    write_bytes: impl FnMut(&mut Output, &[u8]),
    mut write_scalar: impl FnMut(&mut Output, ScalarType),
) {
    let result =
        try_encode_structural_path_segment(output, segment, write_bytes, |output, scalar| {
            write_scalar(output, scalar);
            Ok::<(), core::convert::Infallible>(())
        });
    match result {
        Ok(()) => {}
        Err(never) => match never {},
    }
}

// @Volatile: tag bytes come from `semantic_vocabulary::structural_path_encoding::SegmentTag`,
// and fixed-width little-endian layouts must stay in sync with every wire/digest decoder
// and the byte-vector assertions in `tests`.
/// Writes one segment, propagating scalar encoding failures without changing its bytes.
pub fn try_encode_structural_path_segment<Output, Error>(
    output: &mut Output,
    segment: &StructuralPathSegment,
    mut write_bytes: impl FnMut(&mut Output, &[u8]),
    mut write_scalar: impl FnMut(&mut Output, ScalarType) -> Result<(), Error>,
) -> Result<(), Error> {
    use SegmentTag as Tag;
    match segment {
        StructuralPathSegment::Field(field) => {
            let mut bytes = [0u8; 5];
            bytes[0] = Tag::Field as u8;
            bytes[1..5].copy_from_slice(&field.0.to_le_bytes());
            write_bytes(output, &bytes);
        }
        StructuralPathSegment::FixedIndex(index) => {
            let mut bytes = [0u8; 9];
            bytes[0] = Tag::FixedIndex as u8;
            bytes[1..9].copy_from_slice(&index.to_le_bytes());
            write_bytes(output, &bytes);
        }
        StructuralPathSegment::Referent => write_bytes(output, &[Tag::Referent as u8]),
        StructuralPathSegment::FixedRange { start, end } => {
            let mut bytes = [0u8; 17];
            bytes[0] = Tag::FixedRange as u8;
            bytes[1..9].copy_from_slice(&start.to_le_bytes());
            bytes[9..17].copy_from_slice(&end.to_le_bytes());
            write_bytes(output, &bytes);
        }
        StructuralPathSegment::RuntimeIndex { index, obligation } => {
            let mut bytes = [0u8; 17];
            bytes[0] = Tag::RuntimeIndex as u8;
            bytes[1..9].copy_from_slice(&index.get().to_le_bytes());
            bytes[9..17].copy_from_slice(&obligation.get().to_le_bytes());
            write_bytes(output, &bytes);
        }
        StructuralPathSegment::Case(case) => {
            let mut bytes = [0u8; 9];
            bytes[0] = Tag::Case as u8;
            bytes[1..9].copy_from_slice(&case.get().to_le_bytes());
            write_bytes(output, &bytes);
        }
        StructuralPathSegment::RepresentationView {
            structural_type,
            stored_scalar,
        } => {
            let mut bytes = [0u8; 10];
            bytes[0] = Tag::RepresentationView as u8;
            bytes[1..9].copy_from_slice(&structural_type.get().to_le_bytes());
            bytes[9] = u8::from(stored_scalar.is_some());
            write_bytes(output, &bytes);
            if let Some(scalar) = stored_scalar {
                write_scalar(output, *scalar)?;
            }
        }
        StructuralPathSegment::AllElements => write_bytes(output, &[Tag::AllElements as u8]),
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::TerminalIdentityIndex;
    use semantic_vocabulary::{ObligationId, StructuralCaseId, StructuralTypeId, ValueId};

    #[test]
    fn segment_bytes_match_the_published_tags_and_payloads() {
        let cases = [
            (
                StructuralPathSegment::Field(TerminalIdentityIndex(0x1234)),
                vec![1, 0x34, 0x12, 0, 0],
            ),
            (
                StructuralPathSegment::FixedIndex(2),
                vec![2, 2, 0, 0, 0, 0, 0, 0, 0],
            ),
            (StructuralPathSegment::Referent, vec![3]),
            (
                StructuralPathSegment::FixedRange { start: 2, end: 7 },
                vec![4, 2, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0],
            ),
            (
                StructuralPathSegment::RuntimeIndex {
                    index: ValueId::new(2).unwrap(),
                    obligation: ObligationId::new(7).unwrap(),
                },
                vec![6, 2, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0],
            ),
            (
                StructuralPathSegment::Case(StructuralCaseId::new(7).unwrap()),
                vec![7, 7, 0, 0, 0, 0, 0, 0, 0],
            ),
            (
                StructuralPathSegment::RepresentationView {
                    structural_type: StructuralTypeId::new(7).unwrap(),
                    stored_scalar: None,
                },
                vec![8, 7, 0, 0, 0, 0, 0, 0, 0, 0],
            ),
            (
                StructuralPathSegment::RepresentationView {
                    structural_type: StructuralTypeId::new(7).unwrap(),
                    stored_scalar: Some(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )),
                },
                vec![8, 7, 0, 0, 0, 0, 0, 0, 0, 1, 0xa5],
            ),
            (StructuralPathSegment::AllElements, vec![10]),
        ];
        for (segment, expected) in cases {
            let mut encoded = Vec::new();
            encode_structural_path_segment(
                &mut encoded,
                &segment,
                Vec::extend_from_slice,
                |output, scalar| {
                    assert_eq!(
                        scalar,
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                    );
                    output.push(0xa5);
                },
            );
            assert_eq!(encoded, expected, "{segment:?}");
            assert_eq!(SegmentTag::from_byte(encoded[0]).unwrap() as u8, encoded[0]);
        }
    }

    #[test]
    fn scalar_failure_propagates_from_a_representation_view() {
        let segment = StructuralPathSegment::RepresentationView {
            structural_type: StructuralTypeId::new(7).unwrap(),
            stored_scalar: Some(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        };
        let mut bytes = Vec::new();
        let result = try_encode_structural_path_segment(
            &mut bytes,
            &segment,
            Vec::extend_from_slice,
            |_, _| Err("unclosed scalar"),
        );
        assert_eq!(result, Err("unclosed scalar"));
        assert_eq!(bytes, [8, 7, 0, 0, 0, 0, 0, 0, 0, 1]);
    }

    #[test]
    fn retired_and_enclosing_tags_are_not_segment_tags() {
        for tag in [0, 5, 9, 11, u8::MAX] {
            assert_eq!(SegmentTag::from_byte(tag), None);
        }
    }
}
