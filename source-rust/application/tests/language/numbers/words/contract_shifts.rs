// Tests shift expressions in `requires` contracts, verifying shifted bounds,
// totality requirements on shift counts, and sign/count-carrier preservation.

use super::program;

const WINDOW: &str = include_str!("../../../fixtures/numeric/run/contract_shifts/main.omg");

#[test]
fn contract_shift_checks_the_shifted_bound_at_the_call() {
    program::assert_silent_return(WINDOW);
    let invalid = WINDOW.replace("85u64", "86u64");
    let (output, report) = program::invoke(&invalid, &["--check"]);
    assert!(
        !output.status.success()
            && report.contains("cannot prove requires contract for call check_window from main")
            && report.contains("86 + (1024 >> 2) <= 341")
            && report.contains("(obligation 3)"),
        "{report}"
    );
}

#[test]
fn contract_shift_requires_a_total_count_before_using_the_bound() {
    let invalid = WINDOW.replace(">> 2u64", ">> 64u64");
    let (output, report) = program::invoke(&invalid, &["--check"]);
    assert!(
        !output.status.success() && report.contains("contract arithmetic is not proved total"),
        "{report}"
    );
}

#[test]
fn contract_shifts_preserve_the_sign_and_the_full_count_carrier() {
    let source = include_str!("../../../fixtures/numeric/run/contract_shifts/policies.omg");
    program::assert_silent_return(source);
    let invalid = source.replace("<<%", "<<");
    let (output, report) = program::invoke(&invalid, &["--check"]);
    assert!(
        !output.status.success() && report.contains("contract arithmetic is not proved total"),
        "{report}"
    );
}
