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
        report.contains("this cast adds `") && report.contains(domain),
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
fn a_vacancy_removed_from_the_region_type_can_be_restored_to_the_same_region() {
    let source = r#"use {omega}/language/core/memory/region.omg as region;
machine carry(
    original: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 4096, 64u64> in |region|::Region::Backed & |region|::Region::Vacant
) -> |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 4096, 64u64> in |region|::Region::Backed & |region|::Region::Vacant
{
    let storage: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 4096, 64u64> in |region|::Region::Backed =
        original as = |region|::Region::Backed - |region|::Region::Vacant;
    storage as = |region|::Region::Backed + |region|::Region::Vacant
}
machine main() {}
"#;
    let (success, report) = inspect_cast(source);
    assert!(success, "{report}");

    let bare = source
        .replace(
            "original: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 4096, 64u64> in |region|::Region::Backed & |region|::Region::Vacant",
            "original: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 4096, 64u64> in |region|::Region::Backed",
        )
        .replace(
            "original as = |region|::Region::Backed - |region|::Region::Vacant;",
            "original;",
        );
    assert_denied(&bare, "Region::Vacant");
}

#[test]
fn an_erased_vacancy_cannot_be_restored_on_another_region() {
    let source = r#"use {omega}/language/core/memory/region.omg as region;
data Pair [linear, erased] {
    first [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 4096, 64u64> in |region|::Region::Backed;
    second [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 8192, 64u64> in |region|::Region::Backed & |region|::Region::Vacant;
}
machine carry(
    vacant: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 4096, 64u64> in |region|::Region::Backed & |region|::Region::Vacant,
    other: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 8192, 64u64> in |region|::Region::Backed
) -> Pair {
    let erased: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 4096, 64u64> in |region|::Region::Backed =
        vacant as = |region|::Region::Backed - |region|::Region::Vacant;
    Pair { first: erased, second: other as = |region|::Region::Backed + |region|::Region::Vacant }
}
machine main() {}
"#;
    assert_denied(source, "Region::Vacant");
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
