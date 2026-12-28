use super::{Reader, Writer, decode_operation_kind, encode_operation_kind};
use semantic_vocabulary::{ObligationId, PlaceId, ValueId};
use terminal_psi::{OperationKind, StructuralAccess, StructuralArgument, StructuralPathSegment};

#[test]
fn element_view_read_encodes_both_paths_independently() {
    use super::super::super::structural_place_wire::encode_structural_path;

    for descriptor in [vec![], vec![StructuralPathSegment::FixedIndex(5)]] {
        for path in [vec![], vec![StructuralPathSegment::FixedIndex(6)]] {
            let source = StructuralArgument {
                place: PlaceId::new(1).unwrap(),
                access: StructuralAccess::SharedBorrow,
                path: descriptor.clone().into(),
            };
            let read = OperationKind::ElementViewRead {
                source,
                index: ValueId::new(2).unwrap(),
                length: ValueId::new(3).unwrap(),
                obligation: ObligationId::new(4).unwrap(),
                path: path.clone(),
            };
            let mut expected = Writer::default();
            expected.u8(160);
            expected.u64(1);
            expected.u8(2);
            encode_structural_path(&mut expected, "descriptor", &descriptor).unwrap();
            for id in 2..=4 {
                expected.u64(id);
            }
            encode_structural_path(&mut expected, "element", &path).unwrap();
            let mut bytes = expected.finish();
            assert_eq!(
                decode_operation_kind(&mut Reader::new(&bytes)).unwrap(),
                read
            );
            let mut encoded = Writer::default();
            encode_operation_kind(&mut encoded, read).unwrap();
            assert_eq!(encoded.finish(), bytes);
            for end in 0..bytes.len() {
                assert!(decode_operation_kind(&mut Reader::new(&bytes[..end])).is_err());
            }
            bytes[9] = 3;
            assert!(decode_operation_kind(&mut Reader::new(&bytes)).is_err());
            bytes[9] = 2;
            bytes[1] = 0;
            assert!(decode_operation_kind(&mut Reader::new(&bytes)).is_err());
        }
    }
}
