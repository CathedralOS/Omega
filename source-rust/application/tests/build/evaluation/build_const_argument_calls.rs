// Integration tests checking compile-time machine calls used as const type arguments inside a Build (`omega --check`), covering nested evaluation, value mismatches, wrong integer carriers, negative array lengths, and runtime-service rejections.

use super::project;

const PRODUCT: &str = "machine main() { let marker: u8 = 0; }\n";

/// Checks a staged project whose Build declares `declarations` and holds a
/// local of the type `held`.
fn check(name: &str, declarations: &str, held: &str) -> (bool, String) {
    let build = format!(
        "use main.omg as app;
{declarations}
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: \"computed\" }};
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    let held: {held};
}}
"
    );
    project::check(
        name,
        &[("main.omg", PRODUCT), ("build.omg", &build)],
        &["--check", "main.omg", "--target", "linux_x86_64"],
    )
}

/// The Build that holds a `Buffer<outer()>` and lends it as a `Buffer<4>`.
fn storage(leaf: &str) -> String {
    format!(
        "data Buffer<const Capacity: u64> {{ slots: [u8; Capacity]; }}
data ComputedStorage {{ buffer: Buffer<outer()>; }}
machine leaf() -> u64 {{ {leaf} }}
machine outer() -> u64 {{
    let buffer: Buffer<leaf()>;
    leaf()
}}
machine four(buffer: @Buffer<4>) -> u64 {{ 4 }}"
    )
}

const LEND: &str = "ComputedStorage;
    let seen: u64 = four(@held.buffer)";

#[test]
fn a_type_applied_at_a_call_is_the_type_applied_at_the_call_s_value() {
    let (compiled, stderr) = check("four", &storage("4"), LEND);
    assert!(compiled, "{stderr}");
}

#[test]
fn a_call_with_another_value_gives_another_type() {
    // `leaf` returns 5, so the field is a `Buffer<5>`: not what `four` takes.
    let (compiled, stderr) = check("five", &storage("5"), LEND);
    assert!(!compiled);
    assert!(
        stderr.contains("type mismatch: the parameter it is passed for requires `Buffer` with `Capacity = 4` but this value supplies 5"),
        "{stderr}"
    );
}

#[test]
fn a_call_returning_another_integer_type_is_rejected_for_its_type() {
    let (compiled, stderr) = check(
        "narrow",
        "data Buffer<const Capacity: u64> { slots: [u8; Capacity]; }
machine narrow() -> u8 { 4 }",
        "Buffer<narrow()>",
    );
    assert!(!compiled);
    assert!(
        stderr.contains(
            "const argument for `Capacity` of `Buffer` must be a `u64`, found a call that \
             returns a `u8`"
        ),
        "{stderr}"
    );
}

#[test]
fn a_negative_value_is_no_array_length() {
    let (compiled, stderr) = check(
        "negative",
        "data Signed<const Capacity: i64> { slots: [u8; Capacity]; }
machine below() -> i64 { 0i64 - 1i64 }",
        "Signed<below()>",
    );
    assert!(!compiled);
    assert!(
        stderr.contains("const argument for `Capacity` of `Signed`")
            && stderr.contains("an applied array length is not a closed nonnegative integer"),
        "{stderr}"
    );
}

#[test]
fn a_call_that_reaches_a_runtime_service_has_no_compile_time_value() {
    let (compiled, stderr) = check(
        "service",
        r"use {omega}/language/core/concurrency/wait_wake.omg;
data Buffer<const Capacity: u64> { slots: [u8; Capacity]; }
machine observed() -> u64 reaches |wait_wake|::WaitWake {
    let word: u64 = 0;
    let _woken: |wait_wake|::WakeCount = |wait_wake|::WaitWake::wake_one(@word);
    word
}",
        "Buffer<observed()>",
    );
    assert!(!compiled);
    assert!(
        stderr.contains("const argument for `Capacity` of `Buffer`")
            && stderr.contains("source invocation requires selected target, scalar or external authority that is not supplied"),
        "{stderr}"
    );
}
