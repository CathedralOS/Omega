//! Record constructors carry a checked byte view's domain through their published field.
use super::program;

#[test]
fn a_nested_record_keeps_the_proved_domain_of_its_byte_field() {
    program::assert_silent_return(
        r#"
use {omega}/language/core/byte_observation/byte_observation.omg as bytes;
domain [u8]::Utf8 requires |bytes|::valid_utf8(@self[..]);
data Message<'text> { text: @'text [u8] in Utf8; }
data Outcome<'text> { case Found(message: Message<'text>); case Missing; }
machine make() -> Outcome {
    Outcome::Found { message: Message { text: "cat" as + Utf8 } }
}
machine main() crashes Trap {
    transition make() {
        Outcome::Found { message } -> done(),
        _ -> fail()
    }
    machine done() {}
    machine fail() { crash Trap; }
}
"#,
    );
}

#[test]
fn a_byte_field_still_requires_its_declared_domain() {
    let (output, report) = program::invoke(
        r#"
use {omega}/language/core/byte_observation/byte_observation.omg as bytes;
domain [u8]::Utf8 requires |bytes|::valid_utf8(@self[..]);
data Message<'text> { text: @'text [u8] in Utf8; }
machine pack<'text>(unproved: @'text [u8]) -> Message<'text> {
    Message { text: unproved }
}
machine main() {}
"#,
        &["--check"],
    );
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("type carries no domain") && report.contains("[u8]::Utf8"),
        "{report}"
    );
}
