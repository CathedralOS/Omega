// We verify that nested data declarations, aliases, and pattern heads preserve distinct owner and
// local generic arguments while keeping runtime value indices and existential witnesses scoped.

use super::program;

const ENVELOPE: &str =
    include_str!("../../../fixtures/generics/run/nested_data_arguments/main.omg");

#[test]
fn nested_data_preserves_distinct_owner_and_local_parameters() {
    program::assert_silent_return(ENVELOPE);
}

#[test]
fn an_unused_owner_parameter_still_distinguishes_nested_records() {
    let constructor = "Envelope::<u32>::Marker";
    assert_eq!(ENVELOPE.matches(constructor).count(), 1);
    let different = ENVELOPE.replace(constructor, "Envelope::<bool8>::Marker");
    let (output, report) = program::invoke(&different, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report
            .contains("requires `Envelope::Marker` with `T = u32`, but this value carries `bool8`"),
        "{report}"
    );
}

#[test]
fn an_enclosing_lifetime_survives_a_nested_package_field() {
    program::assert_silent_return(include_str!(
        "../../../fixtures/generics/run/nested_borrowed_payload/main.omg"
    ));
}

#[test]
fn transparent_aliases_forward_scoped_type_arguments() {
    program::assert_silent_return(include_str!(
        "../../../fixtures/generics/run/nested_alias_arguments/main.omg"
    ));
}

const APPLIED_PATTERNS: &str =
    include_str!("../../../fixtures/generics/run/applied_pattern_heads/main.omg");

#[test]
fn applied_heads_select_both_payload_and_payload_free_cases() {
    program::assert_silent_return(APPLIED_PATTERNS);
}

#[test]
fn case_heads_check_their_owner_even_when_payloads_have_the_same_type() {
    let phantom = APPLIED_PATTERNS.replace("case Value(value: T)", "case Value(value: u32)");
    for arm in ["Value { value } ->", "Empty ->"] {
        let head = format!("Envelope::<u32>::Body::{arm}");
        assert_eq!(phantom.matches(&head).count(), 1);
        let mismatched = phantom.replace(&head, &format!("Envelope::<bool8>::Body::{arm}"));
        let (output, report) = program::invoke(&mismatched, &["--check"]);
        assert!(!output.status.success(), "{report}");
        assert!(
            report.contains("the case pattern requires `Envelope::Body` with `T = bool8`, but this value carries `u32`"),
            "{report}"
        );
    }
}

#[test]
fn applied_alias_cases_drive_transition_coverage_and_bindings() {
    program::assert_silent_return(include_str!(
        "../../../fixtures/generics/run/applied_transition_heads/main.omg"
    ));
}

#[test]
fn a_lifetime_and_static_owner_passes_its_some_witness_only_through_nested_parameters() {
    let source = r#"
data Outer<'a, T> {
    inner: Inner;
    data Inner { value: @'a T; }
}
data Packet<'a, T, some S> {
    header: T;
    payload: Payload<S>;
    data Payload<U> { head: T; value: @'a U; }
}
data Item { flag: bool8; }
machine make_outer<'a>(item: @'a Item) -> Outer<'a, Item> {
    Outer::<'a, Item> { inner: Outer::<'a, Item>::Inner { value: item } }
}
machine check<'a>(p: @Packet<'a, u32>::Payload<Item>) -> bool8 {
    p.head == 5u32 && p.value.flag
}
machine exercise<'a>(item: @'a Item) -> bool8 {
    let outer: Outer<'a, Item> = make_outer(item);
    let p: Packet<'a, u32>::Payload<Item> =
        Packet::<'a, u32>::Payload::<Item> { head: 5u32, value: item };
    outer.inner.value.flag && check(@p)
}
machine main() crashes? Trap {
    let item: Item = Item { flag: true };
    match exercise(@item) { true -> done(), false -> wrong() };
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);

    let constructed_package = source.replace(
        "    outer.inner.value.flag && check(@p)",
        "    let pkt: Packet<'a, u32> = Packet::<'a, u32> {\n        header: 5u32,\n        payload: Packet::<'a, u32>::Payload::<Item> { head: 5u32, value: item },\n    };\n    outer.inner.value.flag && check(@p) && pkt.header == 5u32",
    );
    let (output, report) = program::invoke(&constructed_package, &["run"]);
    assert!(output.status.success(), "{report}");
    assert!(output.stdout.is_empty(), "{report}");

    let direct_some = r#"
data Packet<'a, T, some S> {
    header: T;
    payload: Payload;
    data Payload { head: T; value: @'a S; }
}
machine main() {}
"#;
    let (output, report) = program::invoke(direct_some, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("unknown type `S`"), "{report}");

    let extra_owner_argument = source.replace(
        "@Packet<'a, u32>::Payload<Item>",
        "@Packet<'a, u32, Item>::Payload<Item>",
    );
    let (output, report) = program::invoke(&extra_owner_argument, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("nested data path requires 1 argument on `Packet`, received 2"),
        "{report}"
    );

    let undeclared_lifetime = r#"
data Holder<'x, U> { value: @'x U; }
data Outer<'a, T> { inner: Holder<'b, T>; }
machine main() {}
"#;
    let (output, report) = program::invoke(undeclared_lifetime, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report
            .contains("this type names the lifetime `'b`, which its declaration does not declare"),
        "{report}"
    );
}

#[test]
fn a_nested_alias_under_a_lifetime_generic_owner_constructs_and_runs() {
    let source = r#"
data Frame<'a, T> {
    data Ref { value: @'a T; }
    data Alias = Ref;
}
data Item { flag: bool8; }
machine exercise<'a>(item: @'a Item) -> bool8 {
    let r: Frame<'a, Item>::Alias = Frame::<'a, Item>::Alias { value: item };
    r.value.flag
}
machine main() crashes? Trap {
    let item: Item = Item { flag: true };
    match exercise(@item) { true -> done(), false -> wrong() };
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);

    let undeclared = source.replace(
        "Frame::<'a, Item>::Alias { value: item }",
        "Frame::<'b, Item>::Alias { value: item }",
    );
    let (output, report) = program::invoke(&undeclared, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("lifetime argument `'b` must name a lifetime in its supplying declaration"),
        "{report}"
    );
}

#[test]
fn an_imported_nested_generic_record_decomposes_in_a_let_pattern() {
    let environment_source = r#"
public data Envelope<T> {
    data Marker [copy] { flag: bool8; }
}
"#;
    let main_source = r#"
use env.omg;
machine main() crashes? Trap {
    let m: |env|::Envelope<u32>::Marker = |env|::Envelope::<u32>::Marker { flag: true };
    let |env|::Envelope<u32>::Marker { flag } = m;
    transition flag { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    program::assert_files_silent_return(&[
        ("env.omg", environment_source),
        ("main.omg", main_source),
    ]);

    let mismatched = main_source.replace(
        "let |env|::Envelope<u32>::Marker { flag } = m;",
        "let |env|::Envelope<bool8>::Marker { flag } = m;",
    );
    let (output, report) = program::invoke_files(
        &[("env.omg", environment_source), ("main.omg", &mismatched)],
        &["--check"],
    );
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains(
            "the record pattern requires `Envelope::Marker` with `T = bool8`, but this value carries `u32`"
        ),
        "{report}"
    );
}

#[test]
fn an_owners_runtime_value_index_is_not_inherited_by_nested_data() {
    let source = r#"
data Frame<T, Limit: u32> {
    value: Holder<Limit>;
    data Holder<Bound: u32> [copy] {
        item: T;
    }
}
machine read(h: Frame<u32>::Holder<10u32>) -> u32 { h.item }
machine main() crashes? Trap {
    let h: Frame<u32>::Holder<10u32> = Frame::<u32>::Holder::<10u32> { item: 5u32 };
    match read(h) == 5u32 { true -> done(), false -> wrong() };
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);

    let applied_on_owner = source.replace(
        "Frame<u32>::Holder<10u32>",
        "Frame<u32, 10u32>::Holder<10u32>",
    );
    let (output, report) = program::invoke(&applied_on_owner, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("nested data path requires 1 argument on `Frame`, received 2"),
        "{report}"
    );

    let direct_index = r#"
data Frame<Limit: u32> {
    data Bad requires self.value < Limit {
        value: u32;
    }
}
machine main() {}
"#;
    let (output, report) = program::invoke(direct_index, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("no visible value declaration"), "{report}");
}
