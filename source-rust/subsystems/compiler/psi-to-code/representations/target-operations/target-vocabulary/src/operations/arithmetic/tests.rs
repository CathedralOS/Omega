// Tests verifying fixed-word width filtering, saturating carrier acceptance, and dense `TrappingForm` ordinal bijections.

use super::{SaturatingCarrier, TrappingForm, TrappingOperation};

#[test]
fn a_fixed_word_keeps_each_width_that_fits_one_register() {
    use super::fixed_integer_word;
    use semantic_vocabulary::{
        ClosedIntegerType, IntegerSign, IntegerType, MachineId, ScalarType, ValueId, WidthParameter,
    };

    let parameter = WidthParameter {
        owner: MachineId::new(1).unwrap(),
        value: ValueId::new(2).unwrap(),
    };
    for sign in [IntegerSign::Unsigned, IntegerSign::Signed] {
        for bits in 1..=128 {
            let integer = IntegerType::new(sign, bits).unwrap();
            let expected = (bits <= 64).then(|| ClosedIntegerType::try_from(integer).unwrap());
            assert_eq!(fixed_integer_word(ScalarType::Integer(integer)), expected);
        }
        for other in [
            IntegerType::parameterized(sign, parameter),
            IntegerType::unbounded(sign),
        ] {
            assert_eq!(fixed_integer_word(ScalarType::Integer(other)), None);
        }
    }
    let address = IntegerType::address(64).unwrap();
    assert_eq!(fixed_integer_word(ScalarType::Integer(address)), None);
    assert_eq!(
        fixed_integer_word(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE
        )),
        None
    );
}

#[test]
fn saturation_requires_a_supported_concrete_fixed_carrier() {
    use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, ValueId, WidthParameter};
    for carrier in SaturatingCarrier::ALL {
        assert_eq!(
            SaturatingCarrier::from_integer(carrier.integer_type()),
            Some(carrier)
        );
    }
    let symbolic = IntegerType::parameterized(
        IntegerSign::Unsigned,
        WidthParameter {
            owner: MachineId::new(1).unwrap(),
            value: ValueId::new(1).unwrap(),
        },
    );
    assert_eq!(SaturatingCarrier::from_integer(symbolic), None);
    assert_eq!(
        SaturatingCarrier::from_integer(IntegerType::new(IntegerSign::Unsigned, 13).unwrap()),
        None
    );
    assert_eq!(
        SaturatingCarrier::from_integer(IntegerType::address(64).unwrap()),
        None
    );
}

#[test]
fn every_form_has_a_distinct_dense_ordinal() {
    for (index, form) in TrappingForm::ALL.iter().enumerate() {
        assert_eq!(usize::from(form.ordinal()), index);
        assert_eq!(TrappingForm::from_ordinal(form.ordinal()), Some(*form));
    }
    assert_eq!(TrappingForm::COUNT, 72);
    assert_eq!(TrappingForm::from_ordinal(72), None);
    for operation in TrappingOperation::ALL {
        for carrier in SaturatingCarrier::ALL {
            assert!(TrappingForm::ALL.contains(&TrappingForm { operation, carrier }));
        }
    }
}
