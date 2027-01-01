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
        let mut widths = super::id_widths::Widths::default();
        widths.operation((&operation).into());
        let mut context = widths.start(&mut tables[crate::columns::BLOCKS]);
        super::write_operation_row(&mut tables, &operation, &mut context).unwrap();
        let mut readers = tables.each_ref().map(|table| Reader::new(table.as_bytes()));
        assert_eq!(
            super::read_operation_row(&mut readers, &mut context).unwrap(),
            operation
        );
        assert_eq!(readers[OPERATIONS].remaining(), 0);
    }
}

// Same directory and operation bytes as the Omega split/join witness.
// Operation 300 defines value 256, a bool8 constant with no qualifications.
#[test]
fn scalar_column_uses_independent_widths() {
    use super::id_widths::BodyColumns;
    use crate::columns::{OPERATIONS, Tables};
    let mut input = Reader::new(&[0x50, 0, 0]);
    let mut columns = BodyColumns::open(&mut input).unwrap();
    let encoded = [44, 1, 1, 0, 1, 5, 8, 0, 0, 2, 1];
    let mut tables: Tables<_> = std::array::from_fn(|_| Reader::new(&[]));
    tables[OPERATIONS] = Reader::new(&encoded);
    let operation = super::read_operation_row(&mut tables, &mut columns).unwrap();
    columns.finish().unwrap();
    assert_eq!(operation.id.get(), 300);
    assert_eq!(tables[OPERATIONS].remaining(), 0);
    let mut output = Tables::default();
    super::write_operation_row(&mut output, &operation, &mut columns).unwrap();
    assert_eq!(output[OPERATIONS].as_bytes(), encoded);
}

// Shared with the Omega column split/join tests. Decode from fixed bytes so
// an encoder and a decoder making the same mistake cannot hide wire drift.
const PROJECTED_RESULT: &[u8] = &[
    1, 2, 128, 3, 9, 1, 0, 0, 0, 1, 0, 0, 0, 1, 7, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 94,
];
const REUSED_RESULT: &[u8] = &[2, 2, 129, 3, 137, 94];

fn check_rows(bytes: &[u8]) -> Result<Vec<Operation>, CodecError> {
    use crate::columns::{OPERATIONS, Tables};
    let mut readers: Tables<_> = std::array::from_fn(|_| Reader::new(&[]));
    readers[OPERATIONS] = Reader::new(bytes);
    let mut writes = Tables::default();
    let mut previous = Default::default();
    let mut emitted = Default::default();
    let mut rows = Vec::new();
    while readers[OPERATIONS].remaining() != 0 {
        let operation = super::read_operation_row(&mut readers, &mut previous)?;
        super::write_operation_row(&mut writes, &operation, &mut emitted)?;
        rows.push(operation);
    }
    assert_eq!(writes[OPERATIONS].as_bytes(), bytes);
    Ok(rows)
}

#[test]
fn structural_column_shares_only_projection_lists_and_resets_at_sixteen_uses() {
    // An unqualified result must not disturb the previous nonempty list.
    let plain = [3, 2, 1, 3, 1, 94];
    let mut bytes = [PROJECTED_RESULT, &plain].concat();
    for _ in 0..15 {
        bytes.extend_from_slice(REUSED_RESULT);
    }
    let operations = check_rows(&bytes).unwrap();
    let original = operations[0].result.as_structural().unwrap();
    let reused = operations[2].result.as_structural().unwrap();
    assert_eq!(original.place.get(), 128);
    assert_eq!(reused.place.get(), 129);
    assert_eq!(original.projected_qualifications.len(), 1);
    assert_eq!(
        original.projected_qualifications,
        reused.projected_qualifications
    );
    assert!(check_rows(&[bytes.as_slice(), REUSED_RESULT].concat()).is_err());
    bytes.extend_from_slice(PROJECTED_RESULT);
    check_rows(&bytes).unwrap();
}

#[test]
fn structural_column_rejects_invalid_or_noncanonical_reuse() {
    assert!(check_rows(REUSED_RESULT).is_err());
    assert!(check_rows(&[PROJECTED_RESULT, PROJECTED_RESULT].concat()).is_err());
    let mut different = PROJECTED_RESULT.to_vec();
    different[18] = 11;
    check_rows(&[PROJECTED_RESULT, &different, REUSED_RESULT].concat()).unwrap();
    for flags in [0, 5, 9, 17, 33, 65, 129] {
        let bad = [1, 2, 1, 3, flags, 0, 0, 0, 0, 94];
        assert!(check_rows(&bad).is_err());
    }
    for end in 1..PROJECTED_RESULT.len() {
        assert!(check_rows(&PROJECTED_RESULT[..end]).is_err());
    }
}

#[test]
fn nested_operands_choose_the_machine_value_width() {
    use crate::columns::{BLOCKS, OPERATIONS, Tables};
    use semantic_vocabulary::ValueId;
    for (maximum, width) in [
        (255, 1),
        (256, 2),
        (65535, 2),
        (65536, 4),
        (u64::from(u32::MAX), 4),
        (1u64 << 32, 8),
        (u64::MAX, 8),
    ] {
        let operation = Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::WrappingIntegerAdd {
                left: ValueId::new(255).unwrap(),
                right: ValueId::new(maximum).unwrap(),
            },
        );
        let mut widths = super::id_widths::Widths::default();
        widths.operation((&operation).into());
        super::observe_inputs(&mut widths, &operation.kind);
        let mut tables = Tables::default();
        let mut columns = widths.start(&mut tables[BLOCKS]);
        super::write_operation_row(&mut tables, &operation, &mut columns).unwrap();
        let bytes = tables[OPERATIONS].as_bytes();
        assert_eq!(bytes.len(), 3 + 2 * width);
        if maximum == 256 {
            assert_eq!(bytes, &[1, 0, 3, 255, 0, 0, 1]);
        }
        for end in 0..=bytes.len() {
            let mut readers = tables.each_ref().map(|table| Reader::new(table.as_bytes()));
            readers[OPERATIONS] = Reader::new(&bytes[..end]);
            let mut columns = super::BodyColumns::open(&mut readers[BLOCKS]).unwrap();
            let decoded = super::read_operation_row(&mut readers, &mut columns);
            if end < bytes.len() {
                assert!(decoded.is_err());
            } else {
                assert_eq!(decoded.unwrap(), operation);
                columns.finish().unwrap();
            }
        }
    }
}
