// Unit tests verifying dense `IeeeFloatArithmeticForm` payload round-trips, arity counts, and float bit-transfer properties.

use crate::IeeeFloatArithmeticForm;

#[test]
fn forms_are_dense_distinct_and_round_trip_their_tags() {
    for (ordinal, form) in IeeeFloatArithmeticForm::ALL.into_iter().enumerate() {
        assert_eq!(usize::from(form.ordinal()), ordinal);
        assert_eq!(form.machine_tag(), IeeeFloatArithmeticForm::FAMILY_TAG);
        assert_eq!(
            IeeeFloatArithmeticForm::from_machine_payload(form.machine_payload()),
            Some(form)
        );
    }
    assert_eq!(
        IeeeFloatArithmeticForm::from_machine_payload(IeeeFloatArithmeticForm::COUNT as u8),
        None
    );
    assert_eq!(IeeeFloatArithmeticForm::ALL.len(), 146);
    for payload in 0_u8..88 {
        let form = IeeeFloatArithmeticForm::from_machine_payload(payload)
            .expect("every pre-extension machine payload remains decodable");
        assert_eq!(form.machine_payload(), payload);
        assert_eq!(form.operation.ordinal(), payload / 2);
        assert_eq!(form.is_binary32(), payload % 2 == 0);
    }
    assert!(IeeeFloatArithmeticForm::ALL.is_sorted());

    let trapping = IeeeFloatArithmeticForm::ALL
        .into_iter()
        .filter(|&form| crate::ieee_float_arithmetic_is_trapping(form))
        .count();
    let ternary = IeeeFloatArithmeticForm::ALL
        .into_iter()
        .filter(|&form| form.operand_count() == 3)
        .count();
    let binary = IeeeFloatArithmeticForm::ALL
        .into_iter()
        .filter(|&form| form.operand_count() == 2)
        .count();
    let unary = IeeeFloatArithmeticForm::ALL
        .into_iter()
        .filter(|&form| form.operand_count() == 1)
        .count();
    assert_eq!(trapping, 16);
    assert_eq!((ternary, binary, unary), (10, 48, 88));

    const F32_BITS: bool =
        crate::is_float_bit_transfer(crate::SelectedInstructionKind::Float32ToBits);
    const NO_TRANSFER: bool =
        crate::is_float_bit_transfer(crate::SelectedInstructionKind::ZeroExtendU32);
    const F64_PROPS: Option<(crate::MachineAlternativeFamily, bool, bool)> =
        crate::float_bit_transfer_properties(crate::SelectedInstructionKind::BitsToFloat64);
    const {
        assert!(F32_BITS);
        assert!(!NO_TRANSFER);
    }
    assert_eq!(
        F64_PROPS,
        Some((crate::MachineAlternativeFamily::BitsToFloat64, false, true))
    );
}
