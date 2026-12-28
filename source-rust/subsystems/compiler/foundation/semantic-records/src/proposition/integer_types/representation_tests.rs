// Integer types occur inline in both scalar values and structural projections.
// Check their layout and the externally visible record and inspection forms.
use super::{
    IntegerKind, IntegerSign, IntegerType, IntegerWidth, MachineId, ScalarType, ValueId,
    WidthParameter,
};

#[test]
fn scalar_type_fits_a_symbolic_width_and_one_tag_word() {
    assert!(size_of::<ScalarType>() <= size_of::<WidthParameter>() + size_of::<u64>());
}

#[test]
fn integer_sign_and_width_survive_storage_and_inspection() {
    let parameter = WidthParameter {
        owner: MachineId::new(7).unwrap(),
        value: ValueId::new(11).unwrap(),
    };
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        for (integer, kind) in [
            (
                IntegerType::new(sign, 4096).unwrap(),
                "Fixed(Bits(4096))".to_owned(),
            ),
            (
                IntegerType::parameterized(sign, parameter),
                format!("Fixed({:?})", IntegerWidth::Parameter(parameter)),
            ),
            (IntegerType::unbounded(sign), "Unbounded".to_owned()),
        ] {
            assert_eq!(integer.sign(), sign);
            assert_eq!(
                format!("{integer:?}"),
                format!("IntegerType {{ kind: {kind}, sign: {sign:?} }}")
            );
            let bytes = record_storage::encode(&integer, Default::default()).unwrap();
            assert_eq!(
                record_storage::decode::<IntegerType>(&bytes, Default::default()).unwrap(),
                integer
            );
        }
    }
    let address = IntegerType::address(64).unwrap();
    assert_eq!(address.sign(), IntegerSign::Unsigned);
    let bytes = record_storage::encode(&address, Default::default()).unwrap();
    assert_eq!(
        record_storage::decode::<IntegerType>(&bytes, Default::default()).unwrap(),
        address
    );
    assert_eq!(
        format!("{address:?}"),
        "IntegerType { kind: Address(64), sign: Unsigned }"
    );
}

#[test]
fn integer_records_reject_invalid_widths() {
    for kind in [
        IntegerKind::Fixed(IntegerSign::Signed, IntegerWidth::Bits(0)),
        IntegerKind::Fixed(IntegerSign::Unsigned, IntegerWidth::Bits(4097)),
        IntegerKind::Address(0),
        IntegerKind::Address(129),
    ] {
        let bytes = record_storage::encode(&kind, Default::default()).unwrap();
        assert!(record_storage::decode::<IntegerType>(&bytes, Default::default()).is_err());
    }
}
