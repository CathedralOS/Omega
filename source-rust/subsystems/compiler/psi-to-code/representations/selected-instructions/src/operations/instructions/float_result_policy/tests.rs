// Unit tests locking `FloatResultPolicyForm` payload stability, gaps, and operand counts.

use crate::*;

#[test]
fn float_result_policy_forms_have_closed_stable_payloads() {
    assert!(FloatResultPolicyForm::ALL.is_sorted());
    for (payload, form) in [0, 1, 6, 7].into_iter().zip(FloatResultPolicyForm::ALL) {
        assert_eq!(form.machine_payload(), payload);
        assert_eq!(form.machine_tag(), 231);
        assert_eq!(
            FloatResultPolicyForm::from_machine_payload(payload),
            Some(form)
        );
        assert_eq!(form.is_binary32(), payload % 2 == 0);
        assert_eq!(form.can_trap(), payload < 2);
        assert_eq!(form.operand_count(), if payload < 2 { 1 } else { 2 });
    }
    for payload in (2..=5).chain(8..=u8::MAX) {
        assert_eq!(FloatResultPolicyForm::from_machine_payload(payload), None);
    }
}
