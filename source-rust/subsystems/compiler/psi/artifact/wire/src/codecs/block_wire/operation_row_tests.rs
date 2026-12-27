// OperationRow framing shared with the hosted block_wire_test.omg.
// These checks stop at the wire layer, before call-site validation.

use super::{CodecError, Reader, Writer, decode_operation, encode_operation};
use semantic_vocabulary::{ContractId, OperationId, ServiceId};
use terminal_psi::{Operation, OperationKind, OperationResult};

#[test]
fn operation_prefix_preserves_present_zero_binding() {
    let mut operation = Operation::unsuspended(
        OperationId::new(9).unwrap(),
        OperationResult::Unit,
        OperationKind::PortWrite {
            service: ServiceId::new(42).unwrap(),
            port: 128,
            value: 1,
        },
    );
    operation.required_contract = Some(ContractId::new(77).unwrap());
    for (binding, prefix) in [
        (
            Some(0),
            &[
                9, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 77, 0, 0, 0, 0, 0, 0, 0, 0,
            ][..],
        ),
        (
            None,
            &[9, 0, 0, 0, 0, 0, 0, 0, 0, 1, 77, 0, 0, 0, 0, 0, 0, 0, 0][..],
        ),
    ] {
        operation.static_reach_binding = binding;
        let mut writer = Writer::default();
        encode_operation(&mut writer, &operation).unwrap();
        let bytes = writer.finish();
        assert_eq!(&bytes[..prefix.len()], prefix);
        assert_eq!(bytes[prefix.len()], 36);
        for end in 0..prefix.len() {
            assert_eq!(
                decode_operation(&mut Reader::new(&bytes[..end])),
                Err(CodecError::UnexpectedEnd)
            );
        }
        let mut reader = Reader::new(&bytes);
        assert_eq!(decode_operation(&mut reader).unwrap(), operation);
        assert_eq!(reader.remaining(), 0);
    }
}

#[test]
fn operation_prefix_rejects_bad_fields_in_order() {
    let mut bytes = [0; 19];
    bytes[8] = 2;
    bytes[9] = 2;
    bytes[18] = 3;
    let rejection = |prefix: &[u8]| decode_operation(&mut Reader::new(prefix)).unwrap_err();
    assert!(matches!(rejection(&bytes), CodecError::ZeroIdentity(_)));
    bytes[0] = 9;
    assert_eq!(rejection(&bytes[..9]), CodecError::InvalidBoolean(2));
    bytes[8] = 0;
    assert_eq!(rejection(&bytes[..10]), CodecError::InvalidBoolean(2));
    bytes[9] = 1;
    assert!(matches!(rejection(&bytes), CodecError::ZeroIdentity(_)));
    bytes[10] = 77;
    assert_eq!(
        rejection(&bytes),
        CodecError::InvalidTag("OperationResult", 3)
    );
}

#[test]
fn compact_rows_keep_optional_zero_and_full_width_ids() {
    use crate::columns::{OPERATIONS, Tables};
    use semantic_vocabulary::SuspensionCrossingId;
    let mut operation = Operation::unsuspended(
        OperationId::new(u64::MAX).unwrap(),
        OperationResult::Unit,
        OperationKind::PortWrite {
            service: ServiceId::new(42).unwrap(),
            port: 128,
            value: 1,
        },
    );
    operation.required_contract = ContractId::new(u64::MAX);
    operation.suspension_crossing = SuspensionCrossingId::new(128);
    for binding in [None, Some(0), Some(u32::MAX)] {
        operation.static_reach_binding = binding;
        let mut tables = Tables::default();
        super::write_operation_row(&mut tables, &operation).unwrap();
        let mut readers = tables.each_ref().map(|table| Reader::new(table.as_bytes()));
        assert_eq!(super::read_operation_row(&mut readers).unwrap(), operation);
        assert_eq!(readers[OPERATIONS].remaining(), 0);
    }
}
