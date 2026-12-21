// Verifies that call-computed const arguments (`Buffer<width(7u8)>`, `Flag<enabled()>`)
// close to their evaluated values before type comparison (`wiki/spec/language/constants.md`).

use super::{program, support};

use program::invoke;
use std::path::PathBuf;

fn fixture(tier: &str) -> PathBuf {
    support::repository_root()
        .join("source-rust/application/tests/fixtures/constants")
        .join(tier)
        .join("closed_const_argument")
}

fn read(tier: &str) -> String {
    std::fs::read_to_string(fixture(tier).join("main.omg")).unwrap()
}

fn refuses_at_buffer_argument(source: &str, expected: &str) {
    let (output, report) = invoke(source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    let (line, call) = source
        .lines()
        .enumerate()
        .find(|(_, line)| line.contains("literal(buffer)"))
        .unwrap();
    let column = call.find("literal(buffer)").unwrap() + "literal(".len() + 1;
    let location = format!("main.omg:{}:{column}", line + 1);
    let message = format!("error: {expected} while reading the body of `computed`");
    let mut lines = report.lines();
    assert!(
        lines.any(|line| line.trim() == message)
            && lines
                .next()
                .is_some_and(|line| line.trim_end().ends_with(&location)),
        "{report}"
    );
}

#[test]
fn a_call_argument_and_the_literal_it_evaluates_to_are_one_type() {
    program::assert_silent_return(&read("run"));
}

#[test]
fn a_call_argument_that_evaluates_to_another_number_is_refused() {
    assert_eq!(read("run").replace("n +% 1u8", "n +% 2u8"), read("fail"));
    let expected = std::fs::read_to_string(fixture("fail").join("expected.txt")).unwrap();
    refuses_at_buffer_argument(&read("fail"), expected.trim_end());
}

// Exercises the same compile-time closure handoff for a `bool` static parameter.
#[test]
fn a_boolean_call_argument_closes_to_its_value() {
    let flags = |value: &str| {
        read("run")
            .replace(
                "machine width(n: u8) -> u8 { n +% 1u8 }",
                &format!("machine width() -> bool8 {{ {value} }}"),
            )
            .replace("Buffer<const N: u8>", "Buffer<const N: bool8>")
            .replace("Buffer<8>", "Buffer<true>")
            .replace("Buffer<width(7u8)>", "Buffer<width()>")
    };
    program::assert_silent_return(&flags("true"));
    refuses_at_buffer_argument(
        &flags("false"),
        "type mismatch: the parameter it is passed for requires `Buffer` with `N = true` but this value supplies false",
    );
}
