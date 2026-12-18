// Unit tests for `ClosedIntegerType` and `ClosedScalarType` covering
// record-storage compatibility, hash parity with `IntegerType`, rigid
// width-parameter rejection, and address, 1-bit, and wide boundaries.

use super::*;
use crate::{MachineId, ValueId};
use std::hash::{Hash, Hasher};

#[derive(Default)]
struct HashBytes(Vec<u8>);

impl Hasher for HashBytes {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }
}

#[test]
fn unbounded_integer_types_preserve_existing_compiler_records() {
    #[derive(record_storage::Record)]
    struct StoredInteger {
        carrier: IntegerCarrier,
        sign: IntegerSign,
        width: IntegerWidth,
    }
    for integer in [
        IntegerType::new(IntegerSign::Signed, 31).unwrap(),
        IntegerType::address(64).unwrap(),
        IntegerType::parameterized(
            IntegerSign::Unsigned,
            WidthParameter {
                owner: MachineId::new(1).unwrap(),
                value: ValueId::new(1).unwrap(),
            },
        ),
    ] {
        let previous = StoredInteger {
            carrier: integer.carrier(),
            sign: integer.sign(),
            width: integer.width().unwrap(),
        };
        let bytes = record_storage::encode(&previous, Default::default()).unwrap();
        assert_eq!(
            record_storage::encode(&integer, Default::default()).unwrap(),
            bytes
        );
        assert_eq!(
            record_storage::decode::<IntegerType>(&bytes, Default::default()).unwrap(),
            integer
        );
    }
}

#[test]
fn closed_callable_descriptors_preserve_exact_contract_ids_without_integer_authority() {
    let first = CallableContractId::new(1).unwrap();
    let second = CallableContractId::new(2).unwrap();
    for contract in [first, second] {
        let scalar = ScalarType::Callable(contract);
        let closed = ClosedScalarType::try_from(scalar).unwrap();
        assert_eq!(closed, ClosedScalarType::Callable(contract));
        assert_eq!(closed.as_checking(), scalar);
        assert_eq!(ScalarType::from(closed), scalar);
        assert_eq!(closed.as_integer(), None);
    }
    assert_ne!(
        ClosedScalarType::Callable(first),
        ClosedScalarType::Callable(second)
    );
}

#[test]
fn closed_descriptors_preserve_legacy_hash_and_width_identity() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        for bits in [1, 8, 13, 32, 64, 128] {
            let raw = IntegerType::new(sign, bits).unwrap();
            let closed = ClosedIntegerType::try_from(raw).unwrap();
            assert_eq!(closed.as_checking(), raw);
            assert_eq!(closed.bits(), bits);
            let mut expected = HashBytes::default();
            IntegerCarrier::Fixed.hash(&mut expected);
            sign.hash(&mut expected);
            bits.hash(&mut expected);
            let mut actual = HashBytes::default();
            raw.hash(&mut actual);
            assert_eq!(actual.0, expected.0);
            let mut projected = HashBytes::default();
            closed.hash(&mut projected);
            assert_eq!(projected.0, expected.0);
            let mut identity = Vec::new();
            raw.write_width_identity(|part| identity.extend_from_slice(part));
            assert_eq!(identity, bits.to_le_bytes());
        }
    }
}

#[test]
fn rigid_widths_keep_owner_identity_and_grant_no_concrete_authority() {
    let parameter = WidthParameter {
        owner: MachineId::new(1).unwrap(),
        value: ValueId::new(2).unwrap(),
    };
    let other_owner = WidthParameter {
        owner: MachineId::new(2).unwrap(),
        ..parameter
    };
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let raw = IntegerType::parameterized(sign, parameter);
        assert_ne!(raw, IntegerType::parameterized(sign, other_owner));
        assert_eq!(raw.bits(), None);
        assert_eq!(raw.minimum_value(), None);
        assert_eq!(raw.maximum_value(), None);
        assert!(!raw.admits(raw.zero()));
        let closed = IntegerType::new(sign, 64).unwrap();
        assert!(!raw.can_widen_to(closed));
        assert!(!closed.can_widen_to(raw));
        assert_eq!(raw.exact_add(raw.zero(), raw.zero()), None);
        assert_eq!(raw.wrapping_add(raw.zero(), raw.zero()), None);
        assert_eq!(
            ClosedIntegerType::try_from(raw),
            Err(IntegerWidthClosureError::Parameter(parameter))
        );
        assert_eq!(
            ClosedScalarType::try_from(ScalarType::Integer(raw)),
            Err(IntegerWidthClosureError::Parameter(parameter))
        );
    }
}

#[test]
fn closed_address_width_and_one_bit_signed_range_are_exact() {
    for bits in [1, 24, 64, 128] {
        let address = ClosedIntegerType::address(bits).unwrap();
        let count = ClosedIntegerType::new(IntegerSign::Unsigned, bits).unwrap();
        assert_eq!(address.bits(), bits);
        assert!(address.is_address());
        assert!(!count.is_address());
        assert_ne!(address, count);
    }
    let signed = ClosedIntegerType::new(IntegerSign::Signed, 1).unwrap();
    assert_eq!(signed.minimum_value(), Some(IntegerValue::Signed(-1)));
    assert_eq!(signed.maximum_value(), Some(IntegerValue::Signed(0)));
    assert!(!signed.as_checking().admits(IntegerValue::Signed(1)));
    assert_eq!(
        signed
            .as_checking()
            .exact_mul(IntegerValue::Signed(-1), IntegerValue::Signed(-1)),
        None
    );
    let wider = FixedInteger::unsigned(257);
    assert_eq!(wider.width(), 257);
    let closed_wide = ClosedIntegerType::from_fixed(wider).unwrap();
    assert_eq!(closed_wide.bits(), 257);
    assert_eq!(closed_wide.minimum_value(), Some(IntegerValue::Unsigned(0)));
    assert_eq!(closed_wide.maximum_value(), None);
    let oversized = FixedInteger::unsigned(u64::from(MAXIMUM_FIXED_INTEGER_WIDTH) + 1);
    assert_eq!(ClosedIntegerType::from_fixed(oversized), None);
}
