// Verifies that erasing a domain from a value's type retains its established
// membership fact on that value while refusing restoration onto a different value.

use super::program;

fn inspect_cast(source: &str) -> (bool, String) {
    let (output, report) = program::invoke(source, &["psi", "inspect", "--machine", "carry"]);
    (output.status.success(), report)
}

fn assert_denied(source: &str, domain: &str) {
    let (success, report) = inspect_cast(source);
    assert!(!success, "{report}");
    assert!(
        report.contains(&format!("this cast adds `{domain}`")),
        "{report}"
    );
    let cast_line = source
        .lines()
        .position(|line| line.contains(" +") && line.contains(" as "))
        .expect("the control spells the cast")
        + 1;
    assert!(
        report.contains(&format!("main.omg:{cast_line}:")),
        "{report}"
    );
}

#[test]
fn a_vacancy_removed_from_the_extent_type_can_be_restored_to_the_same_extent() {
    let source = r#"use {omega}/language/core/memory/extent.omg as extent;
machine carry(original: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant)
    -> |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant
{
    let storage: |extent|::Extent in |extent|::Extent::Granted =
        original as = |extent|::Extent::Granted - |extent|::Extent::Vacant;
    storage as = |extent|::Extent::Granted + |extent|::Extent::Vacant
}
machine main() {}
"#;
    let (success, report) = inspect_cast(source);
    assert!(success, "{report}");

    let bare = source
        .replace("Granted & |extent|::Extent::Vacant)", "Granted)")
        .replace(
            "original as = |extent|::Extent::Granted - |extent|::Extent::Vacant;",
            "original;",
        );
    assert_denied(&bare, "Extent::Vacant");
}

#[test]
fn an_erased_vacancy_cannot_be_restored_on_another_extent() {
    let source = r#"use {omega}/language/core/memory/extent.omg as extent;
data Pair {
    first: |extent|::Extent in |extent|::Extent::Granted;
    second: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant;
}
machine carry(vacant: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant, other: |extent|::Extent in |extent|::Extent::Granted) -> Pair {
    let erased: |extent|::Extent in |extent|::Extent::Granted = vacant as = |extent|::Extent::Granted - |extent|::Extent::Vacant;
    Pair { first: erased, second: other as = |extent|::Extent::Granted + |extent|::Extent::Vacant }
}
machine main() {}
"#;
    assert_denied(source, "Extent::Vacant");
}

#[test]
fn erasing_a_scalar_membership_preserves_its_fact_on_the_original_value() {
    let source = r#"use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
domain u64::Stamped access |layout|::IssuedBy<|reflect|::callable(Source::issue)>;
boundary trait Source { machine issue() -> u64 in Stamped reaches none; }
machine carry(original: u64 in Stamped) -> u64 in Stamped {
    let plain: u64 = original as -Stamped;
    plain as +Stamped
}
machine main() {}
"#;
    let (success, report) = inspect_cast(source);
    assert!(success, "{report}");
    let bare = source
        .replace("original: u64 in Stamped", "original: u64")
        .replace("original as -Stamped;", "original;");
    assert_denied(&bare, "u64::Stamped");
}

#[test]
fn mutable_domain_is_restored_on_return_and_available_to_the_caller() {
    let source = r#"
public data Idx [copy] { i: u64; }
public domain Idx::InBounds requires self.i < 4u64;
public machine bump(index: @mutable Idx in Idx::InBounds) {
    index.i = 9999u64;
    index.i = 2u64;
}
machine consume(index: Idx in Idx::InBounds) {}
machine main() {
    mutable index: Idx in Idx::InBounds = Idx { i: 1u64 } as +Idx::InBounds;
    bump(@mutable index);
    consume(index);
}
"#;
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(output.status.success(), "{report}");

    let corrupt = source.replace("index.i = 2u64;", "");
    let (output, report) = program::invoke(&corrupt, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove ensures contract for exit from bump"),
        "{report}"
    );

    // The caller cannot reuse the old field value after the mutable call.
    let stale = source.replace(
        "machine consume(index: Idx in Idx::InBounds) {}",
        "machine consume(index: Idx in Idx::InBounds) requires index.i == 1u64 {}",
    );
    let (output, report) = program::invoke(&stale, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove requires contract for call consume"),
        "{report}"
    );
}
