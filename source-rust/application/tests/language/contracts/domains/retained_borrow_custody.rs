// Verifies that an owned return value or struct field cannot retain content-bearing
// domain custody sourced only from a borrowed parameter.

use super::program;

const PRELUDE: &str = r#"use {omega}/language/core/memory/content.omg;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;
data ByteUnit {}
data Buffer { value: u64; }
domain Buffer::Owned access |layout|::IssuedBy<|reflect|::callable(Roots::grant)>;
boundary trait Roots {
    machine grant(root: Buffer) -> Buffer reaches none ensures result in Buffer::Owned;
}
machine Owned::content(buffer: @Buffer) -> |content|::CountedQuantity<ByteUnit>
satisfies |content|::Content<Buffer, |content|::CountedQuantity<ByteUnit>>::project {
    |content|::CountedQuantity { magnitude: Nat::Succ { prev: Nat::Zero } }
}
data Pending<'source> { slot: u64; }
data Wrapper<'source> { backing: Buffer in Buffer::Owned; }
"#;

fn check(reader: &str) -> (bool, String) {
    let source = format!("{PRELUDE}boundary trait Reader {{\n{reader}\n}}\nmachine main() {{}}\n");
    let (output, report) = program::invoke(&source, &["psi", "inspect", "--machine", "main"]);
    (output.status.success(), report)
}

#[test]
fn a_result_keeps_borrowed_content_only_through_an_owned_input_or_the_borrow_lifetime() {
    let (success, report) = check(
        "    machine register<'source>(buffer: @'source Buffer in Buffer::Owned) -> Pending<'source> reaches none;\n    machine keep(root: Buffer in Buffer::Owned) -> Buffer reaches none ensures result in Buffer::Owned;",
    );
    assert!(success, "{report}");

    let (success, report) = check(
        "    machine redeem(buffer: @Buffer in Buffer::Owned) -> Buffer reaches none ensures result in Buffer::Owned;",
    );
    assert!(!success, "{report}");
    assert!(
        report.contains(
            "callable `Reader::redeem` returns content-bearing custody `Buffer::Owned` sourced only from borrowed parameter `buffer`"
        ),
        "{report}"
    );

    let (success, report) = check(
        "    machine wrap<'s>(buffer: @'s Buffer in Buffer::Owned) -> Wrapper<'s> reaches none;",
    );
    assert!(!success, "{report}");
    assert!(
        report.contains("sourced only from borrowed parameter `buffer` through a structural field"),
        "{report}"
    );
}
