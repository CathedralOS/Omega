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
}
