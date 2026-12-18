// Wire-compatibility tests verifying that `ElementViewRead` tags 81 and 92
// preserve their legacy byte layout for whole-descriptor and projected reads.

use super::{Reader, Writer, decode_operation_kind, encode_operation_kind};
use semantic_vocabulary::{ObligationId, PlaceId, ValueId};
use terminal_psi::{OperationKind, StructuralAccess, StructuralArgument, StructuralPathSegment};

#[test]
fn both_whole_descriptor_read_tags_keep_the_legacy_bytes() {
    use super::super::super::structural_place_wire::encode_structural_path;
    let source =
        StructuralArgument::whole(PlaceId::new(1).unwrap(), StructuralAccess::SharedBorrow);
    for (tag, path) in [
        (81, vec![]),
        (92, vec![StructuralPathSegment::FixedIndex(1)]),
    ] {
        let read = OperationKind::ElementViewRead {
            source: source.clone(),
            index: ValueId::new(2).unwrap(),
            length: ValueId::new(3).unwrap(),
            obligation: ObligationId::new(4).unwrap(),
            path: path.clone(),
        };
        let mut legacy = Writer::default();
        legacy.u8(tag);
        for id in 1..=4 {
            legacy.u64(id);
        }
        if !path.is_empty() {
            encode_structural_path(&mut legacy, "element view read path", &path).unwrap();
        }
        let legacy = legacy.finish();
        assert_eq!(
            decode_operation_kind(&mut Reader::new(&legacy)).unwrap(),
            read
        );
        let mut encoded = Writer::default();
        encode_operation_kind(&mut encoded, read).unwrap();
        assert_eq!(encoded.finish(), legacy);
    }
}
