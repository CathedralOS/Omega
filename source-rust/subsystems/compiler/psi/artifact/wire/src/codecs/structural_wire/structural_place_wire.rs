// Encodes and decodes structural argument lists and affine cleanup actions, re-exporting
// structural path codecs from `psi_declaration_encoding::places`.

use crate::codec_error::CodecError;
use crate::sections::semantic_module::wire::{Reader, Writer};
use crate::wire_fields::{
    Argument, ClaimTransfers, Field, Id, Ids, List, Path, wire_enum, wire_record,
};

use terminal_psi::{
    OwnedCleanupInvocation, StructuralAffineDiscard, StructuralArgument,
    TerminalAffineCleanupAction,
};

pub(crate) use psi_declaration_encoding::places::*;

// Borrowed-cleanup tags 3 and 5 remain retired. An owned call keeps its
// exact source, access, path and claim correspondence.
wire_record! {
    ResidualDiscard: StructuralAffineDiscard {
        place: Id,
        path: Path,
        structural_type: Id,
    }
    OwnedCleanup: OwnedCleanupInvocation {
        subject: Argument,
        structural_type: Id,
        cleanup_machine: Id,
        claim_transfers: ClaimTransfers,
        requirement_obligations: Ids,
    }
}

// @Volatile: Cleanup tags intentionally skip 3 and 5 (retired borrowed-cleanup tags); keep
// discriminants 1, 2, 4, 6 synchronized with `encoding.md`.
wire_enum! {
    Cleanup: TerminalAffineCleanupAction, "TerminalAffineCleanupAction" {
        1 => DiscardRoot(place: Id),
        2 => DiscardResidual(discard: ResidualDiscard),
        4 => RetireHome(place: Id),
        6 => InvokeOwned(cleanup: OwnedCleanup),
    }
}

pub(crate) fn encode_structural_arguments(
    writer: &mut Writer,
    arguments: &[StructuralArgument],
) -> Result<(), CodecError> {
    writer.counted("structural arguments", arguments, Argument::write)
}

pub(crate) fn decode_structural_arguments(
    reader: &mut Reader<'_>,
) -> Result<Vec<StructuralArgument>, CodecError> {
    List::<Argument>::read(reader)
}

pub(crate) fn encode_affine_cleanup_action(
    writer: &mut Writer,
    action: &TerminalAffineCleanupAction,
) -> Result<(), CodecError> {
    Cleanup::write(writer, action)
}

pub(crate) fn decode_affine_cleanup_action(
    reader: &mut Reader<'_>,
) -> Result<TerminalAffineCleanupAction, CodecError> {
    Cleanup::read(reader)
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{ClaimId, MachineId, ObligationId, PlaceId, StructuralTypeId};
    use terminal_psi::{StructuralPathSegment, TerminalIdentityIndex};

    #[test]
    fn declared_lifetime_families_round_trip_without_becoming_operand_paths() {
        use super::super::module_wire::closed_conformance_wire::ResultLifetime;
        use super::super::wire_fields::Field;
        use semantic_vocabulary::StructuralCaseId;
        use terminal_psi::{BoundaryLifetimeDependency, DeclaredResultLifetime, StructuralAccess};

        let path = vec![
            StructuralPathSegment::Field(TerminalIdentityIndex(3)),
            StructuralPathSegment::Case(StructuralCaseId::new(1).unwrap()),
            StructuralPathSegment::Field(TerminalIdentityIndex(4)),
            StructuralPathSegment::AllElements,
            StructuralPathSegment::Field(TerminalIdentityIndex(5)),
        ];
        let lifetime = DeclaredResultLifetime {
            inputs: vec![BoundaryLifetimeDependency::Stored {
                argument_index: 0,
                path: path.clone(),
                access: StructuralAccess::SharedBorrow,
            }],
            results: vec![path.clone()],
        };
        let mut writer = Writer::default();
        ResultLifetime::write(&mut writer, &lifetime).unwrap();
        let bytes = writer.finish();
        let mut reader = Reader::new(&bytes);
        assert_eq!(ResultLifetime::read(&mut reader).unwrap(), lifetime);
        assert_eq!(reader.remaining(), 0);

        let mut writer = Writer::default();
        encode_declared_lifetime_path(&mut writer, &path).unwrap();
        let family_bytes = writer.finish();
        let concrete_refusal = CodecError::MalformedStructuralFoundation(
            "returned-origin interpretation is not an operand or owned path",
        );
        assert_eq!(
            encode_structural_path(&mut Writer::default(), "operand", &path),
            Err(concrete_refusal.clone())
        );
        assert_eq!(
            decode_structural_path(&mut Reader::new(&family_bytes)),
            Err(concrete_refusal)
        );
        let backing = [terminal_psi::ReferenceOriginProjection::Exact(
            StructuralPathSegment::AllElements,
        )];
        let backing_refusal = CodecError::MalformedStructuralFoundation(
            "qualification wildcard is not a reference origin",
        );
        assert_eq!(
            encode_reference_origin_path(&mut Writer::default(), "backing", &backing),
            Err(backing_refusal.clone())
        );
        assert_eq!(
            decode_reference_origin_path(&mut Reader::new(&family_bytes)),
            Err(backing_refusal)
        );

        let dynamic = [StructuralPathSegment::FixedRange { start: 0, end: 1 }];
        let family_refusal = CodecError::MalformedStructuralFoundation(
            "declared lifetime path is not a static family",
        );
        assert_eq!(
            encode_declared_lifetime_path(&mut Writer::default(), &dynamic),
            Err(family_refusal.clone())
        );
        let mut writer = Writer::default();
        encode_structural_path(&mut writer, "operand", &dynamic).unwrap();
        let dynamic_bytes = writer.finish();
        assert_eq!(
            decode_declared_lifetime_path(&mut Reader::new(&dynamic_bytes)),
            Err(family_refusal)
        );
    }

    #[test]
    fn origin_family_wire_is_distinct_from_an_executable_path() {
        use terminal_psi::ReferenceOriginProjection::{Element, Exact};
        let path = vec![
            Exact(StructuralPathSegment::Field(TerminalIdentityIndex(14))),
            Element,
            Exact(StructuralPathSegment::RepresentationView {
                structural_type: StructuralTypeId::new(2).unwrap(),
                stored_scalar: None,
            }),
            Element,
            Exact(StructuralPathSegment::Referent),
        ];
        let mut writer = Writer::default();
        encode_reference_origin_path(&mut writer, "origin", &path).unwrap();
        let bytes = writer.finish();
        let mut reader = Reader::new(&bytes);
        assert_eq!(decode_reference_origin_path(&mut reader).unwrap(), path);
        assert_eq!(reader.remaining(), 0);
        assert!(matches!(
            decode_structural_path(&mut Reader::new(&bytes)),
            Err(CodecError::InvalidTag("StructuralPathSegment", 9))
        ));
    }

    #[test]
    fn exact_origin_projection_retains_existing_wire_bytes() {
        let path = vec![
            StructuralPathSegment::Field(TerminalIdentityIndex(14)),
            StructuralPathSegment::FixedIndex(7),
            StructuralPathSegment::Referent,
        ];
        let mut ordinary = Writer::default();
        encode_structural_path(&mut ordinary, "path", &path).unwrap();
        let mut origin = Writer::default();
        let path = path
            .into_iter()
            .map(terminal_psi::ReferenceOriginProjection::Exact)
            .collect::<Vec<_>>();
        encode_reference_origin_path(&mut origin, "origin", &path).unwrap();
        assert_eq!(ordinary.finish(), origin.finish());
    }

    #[test]
    fn owned_cleanup_round_trip_retains_source_path_transfers_and_proofs() {
        let mut encodings = Vec::new();
        for path in [
            Vec::new(),
            vec![StructuralPathSegment::Field(TerminalIdentityIndex(14))],
            vec![
                StructuralPathSegment::Field(TerminalIdentityIndex(14)),
                StructuralPathSegment::FixedIndex(1),
            ],
        ] {
            let action = TerminalAffineCleanupAction::InvokeOwned(OwnedCleanupInvocation {
                subject: StructuralArgument {
                    place: PlaceId::new(1).unwrap(),
                    access: terminal_psi::StructuralAccess::Owned,
                    path: path.into(),
                },
                structural_type: StructuralTypeId::new(2).unwrap(),
                cleanup_machine: MachineId::new(3).unwrap(),
                claim_transfers: vec![terminal_psi::ClaimTransfer {
                    claim: ClaimId::new(4).unwrap(),
                    argument_index: 0,
                    path: vec![StructuralPathSegment::FixedIndex(2)].into(),
                }],
                requirement_obligations: vec![ObligationId::new(6).unwrap()],
            });
            let mut writer = Writer::default();
            encode_affine_cleanup_action(&mut writer, &action).unwrap();
            let encoded = writer.finish();
            assert_eq!(encoded[0], 6);
            let mut reader = Reader::new(&encoded);
            assert_eq!(decode_affine_cleanup_action(&mut reader).unwrap(), action);
            assert_eq!(reader.remaining(), 0);
            assert!(!encodings.contains(&encoded));
            encodings.push(encoded);
        }
    }

    #[test]
    fn borrowed_cleanup_tags_are_retired() {
        for tag in [3, 5] {
            assert_eq!(
                decode_affine_cleanup_action(&mut Reader::new(&[tag])),
                Err(CodecError::InvalidTag("TerminalAffineCleanupAction", tag)),
            );
        }
    }

    #[test]
    fn owned_cleanup_wire_change_rejects_previous_module_version() {
        for previous in [275_u16, 276] {
            let mut encoded = super::super::MAGIC.to_vec();
            crate::codec_bytes::push_encoded(&mut encoded, previous.to_le_bytes());
            assert!(matches!(
                super::super::decode_module(&encoded),
                Err(CodecError::UnsupportedFormatMarker(marker)) if marker == previous
            ));
        }
    }
}
