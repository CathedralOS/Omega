//! A quotient of plain copyable data now runs: `Representative { value: 11 }
//! as EquivalenceClass` stores the class as its representative, and the
//! program reads it only through `Quotient::lift`, which calls the selected
//! representative operation. Before, the ordinary reader refused quotient data
//! outright, so the nineteen programs under
//! `samples/spec/verification/quotient_closed_literal/` could not compile.
//!
//! `wiki/spec/proofs/quotients.md`: a class is formed by `as`, eliminated
//! only by `Quotient::lift` or `Quotient::define`, and each elimination is
//! judged by its selected congruence theorem.
//!
//! An operation may also return a class: `class_result` sends a class to a
//! class through `Quotient::define` and `Quotient::lift`, and its congruence
//! theorem relates the two results by the quotient's relation, `ensures
//! equivalent(representative(left), representative(right))`. Before, the
//! contract reader had no value for a machine call that returns data, so it
//! refused that theorem ("clause operation has no supplying declaration"),
//! and the congruence check accepted the result relation only when it was
//! written as a comparison.
//!
//! The run program picks one of two classes at a join and lifts it with the
//! constant `3i32`. Each twin changes one thing and is refused: a constant
//! that misses `representative`'s precondition, a congruence theorem that
//! relates the left representative to itself, and a carrier that is not
//! copyable.

use super::{program, support};

use program::invoke;

fn fixture(tier: &str, case: &str) -> String {
    let path = support::repository_root()
        .join("source-rust/application/tests/fixtures/quotients")
        .join(tier)
        .join(case)
        .join("main.omg");
    std::fs::read_to_string(path).unwrap()
}

/// The run program with `from` replaced by `to` is refused by `--check`
/// with each `expected` line.
fn refused(from: &str, to: &str, expected: &[&str]) {
    let run = fixture("run", "lifted_join");
    assert_eq!(run.matches(from).count(), 1, "the change has one site");
    let (output, report) = invoke(&run.replace(from, to), &["--check"]);
    assert!(!output.status.success(), "{report}");
    for expected in expected {
        assert!(report.contains(expected), "{expected}: {report}");
    }
}

#[test]
fn a_lifted_quotient_runs_natively_and_in_psi() {
    program::assert_silent_return(&fixture("run", "lifted_join"));
}

#[test]
fn a_stored_quotient_requires_the_fourth_equivalence_law() {
    let run = fixture("run", "lifted_join");
    let row = "    machine proofs_agree(a: Representative, b: Representative)\n    ensures |relation|::IsMere(equivalent(a, b)) { }\n";
    assert_eq!(run.matches(row).count(), 1);
    let plain = run
        .replace(row, "")
        .replace("::MereEquivalence<", "::Equivalence<");
    let (output, report) = invoke(&plain, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("quotient must select a closed MereEquivalence conformance"),
        "{report}"
    );
}

#[test]
fn a_stored_quotient_requires_proof_agreement_for_both_inputs() {
    refused(
        "ensures |relation|::IsMere(equivalent(a, b))",
        "ensures |relation|::IsMere(equivalent(a, a))",
        &["is not the `proofs_agree` law"],
    );
}

#[test]
fn a_lift_argument_must_meet_the_representative_precondition() {
    refused(
        "(value, 3i32)",
        "(value, 4i32)",
        &["cannot prove requires contract for call representative from lifted: amount == 3"],
    );
}

#[test]
fn a_congruence_theorem_must_relate_both_representatives() {
    refused(
        "ensures representative(left, amount) == representative(right, amount)",
        "ensures representative(left, amount) == representative(left, amount)",
        &["quotient congruence representative call passes the wrong formal"],
    );
}

#[test]
fn an_executable_quotient_carrier_must_be_copyable() {
    refused(
        "data Representative [copy] { value: i32; }",
        "data Representative { value: i32; }",
        &["executable quotient carrier must be copyable without cleanup"],
    );
}

/// `class_result` with `from` replaced by `to` is refused by `--check` with
/// `expected`.
fn class_result_refused(from: &str, to: &str, expected: &str) {
    let run = fixture("run", "class_result");
    assert_eq!(run.matches(from).count(), 1, "the change has one site");
    let (output, report) = invoke(&run.replace(from, to), &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains(expected), "{expected}: {report}");
}

#[test]
fn an_operation_that_returns_a_class_runs_natively_and_in_psi() {
    program::assert_silent_return(&fixture("run", "class_result"));
}

fn opaque_member_refused(case: &str, original: &str, replacement: &str, field: &str) {
    let source = fixture("run", case);
    assert_eq!(source.matches(original).count(), 1);
    let (output, report) = invoke(&source.replace(original, replacement), &["--check"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains(&format!("cannot access field `{field}` of opaque quotient"))
            && report.contains("`Quotient::lift` or `Quotient::define`"),
        "{report}"
    );
}

#[test]
fn a_quotient_exposes_no_carrier_fields_on_parameters_or_call_results() {
    opaque_member_refused(
        "class_result",
        "Quotient::define::<representative_value, value_respects>(value)",
        "value.value",
        "value",
    );
    opaque_member_refused(
        "class_result",
        "observe(admitted(first))",
        "admitted(first).value",
        "value",
    );
}

#[test]
fn a_generic_quotient_hides_even_the_key_used_by_its_relation() {
    opaque_member_refused(
        "generic_stored",
        "Quotient::lift::<key, respects_key>(value)",
        "value.payload as i32",
        "payload",
    );
    opaque_member_refused(
        "generic_stored",
        "machine inspect(value: ByKey<u8>) -> i32 {",
        "machine inspect(value: ByKey<u8>) -> i32 requires value.key.value == 9 {",
        "key",
    );
    opaque_member_refused(
        "generic_stored",
        "let same_key<T [copy]>(a: Tagged<T>, b: Tagged<T>): |proof|::Type<0> =",
        "let bad_key(value: ByKey<u8>): i32 = value.key.value;\nlet same_key<T [copy]>(a: Tagged<T>, b: Tagged<T>): |proof|::Type<0> =",
        "key",
    );
    opaque_member_refused(
        "generic_stored",
        "let same_key<T [copy]>(a: Tagged<T>, b: Tagged<T>): |proof|::Type<0> =",
        "let bad_generic_key<T [copy]>(value: ByKey<T>): i32 = value.key.value;\nlet same_key<T [copy]>(a: Tagged<T>, b: Tagged<T>): |proof|::Type<0> =",
        "key",
    );
}

#[test]
fn the_ordinary_carrier_still_selects_its_declared_fields() {
    let source = fixture("run", "generic_stored");
    let observe = "inspect(classify(a))";
    assert_eq!(source.matches(observe).count(), 1);
    let (output, report) = invoke(&source.replace(observe, "a.key.value"), &["--check"]);
    assert!(output.status.success(), "{report}");
    let same_key = "let same_key<T [copy]>(a: Tagged<T>, b: Tagged<T>): |proof|::Type<0> =";
    assert_eq!(source.matches(same_key).count(), 1);
    let with_math_projection = source.replace(
        same_key,
        "let carrier_key_value<T [copy]>(a: Tagged<T>): i32 = a.key.value;\nlet same_key<T [copy]>(a: Tagged<T>, b: Tagged<T>): |proof|::Type<0> =",
    );
    let (output, report) = invoke(&with_math_projection, &["--check"]);
    assert!(output.status.success(), "{report}");
    let (output, report) = invoke(&source.replace(observe, "a.key.missing"), &["--check"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("data `Key` has no field `missing`"),
        "{report}"
    );
}

#[test]
fn a_class_result_theorem_must_relate_both_representatives() {
    class_result_refused(
        "ensures equivalent(representative(left), representative(right))",
        "ensures equivalent(representative(left), representative(left))",
        "quotient congruence representative call passes the wrong formal",
    );
}

#[test]
fn a_class_result_theorem_is_proved_from_related_representatives() {
    // Without the premise nothing relates what `representative` returns
    // for `left` to what it returns for `right`.
    class_result_refused(
        "machine representative_respects(left: Representative, right: Representative)
requires equivalent(left, right)
",
        "machine representative_respects(left: Representative, right: Representative)
",
        "cannot prove ensures contract for exit from representative_respects",
    );
}

#[test]
fn a_generic_stored_quotient_uses_the_relation_at_its_closed_carrier() {
    program::assert_silent_return(&fixture("run", "generic_stored"));
}

#[test]
fn a_generic_stored_quotient_rejects_a_witness_at_a_different_carrier() {
    let source = fixture("run", "generic_stored");
    let selection = "as SameKey<T>;";
    assert_eq!(source.matches(selection).count(), 1);
    let (output, report) = invoke(&source.replace(selection, "as SameKey<u64>;"), &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("different carrier"), "{report}");
}

#[test]
fn two_generic_stored_quotient_applications_keep_their_own_carrier() {
    let run = fixture("run", "generic_stored");
    let mut source = run.replace(
        "transition inspect(classify(a))",
        "take_wide(classify_wide(Tagged::<u64> { key: Key { value: 8 }, payload: 300u64 }));\n    transition inspect(classify(a))",
    );
    assert_ne!(source, run);
    source.push_str("\nmachine classify_wide(a: Tagged<u64>) -> ByKey<u64> { a as ByKey<u64> }\nmachine take_wide(value: ByKey<u64>) { }\n");
    program::assert_silent_return(&source);
}

#[test]
fn a_generic_stored_quotient_must_prove_its_open_and_closed_laws() {
    let run = fixture("run", "generic_stored");
    let original = "requires same_key::<T>(a, b) ensures same_key::<T>(b, a)";
    assert_eq!(run.matches(original).count(), 1);
    let source = run.replace(original, "ensures same_key::<T>(b, a)");
    let (output, report) = invoke(&source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    for argument in ["T", "u8"] {
        let expected = format!(
            "cannot prove ensures contract for `SameKey::symmetric`: same_key::<{argument}>(b, a)"
        );
        assert!(report.contains(&expected), "{report}");
    }
}

#[test]
fn a_generic_stored_quotient_checks_the_nested_type_in_its_relation() {
    // Both key types store one i32. Their type arguments must still distinguish them.
    let run = fixture("run", "generic_stored")
        .replace("data Key [copy]", "data Key<T [copy]> [copy]")
        .replace("key: Key;", "key: Key<T>;")
        .replace("Identity::<Key>", "Identity::<Key<T>>")
        .replace("key: Key {", "key: Key::<u8> {");
    program::assert_silent_return(&run);

    let written = "Identity::<Key<T>>";
    assert_eq!(run.matches(written).count(), 1);
    let wrong = run.replace(written, "Identity::<Key<u64>>");
    let (output, report) = invoke(&wrong, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("Identity operand differs from the written carrier"),
        "{report}"
    );
}
