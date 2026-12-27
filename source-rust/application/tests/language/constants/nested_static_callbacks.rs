// Verifies that a nested machine passed as a static callback inherits its enclosing
// invocation's static constants while still checking ordinary argument contracts.

use super::program;

const SOURCE: &str = r#"data StepFn = machine(value: u64) -> u64 reaches none;
machine invoke<const Step: StepFn>(input: u64) -> u64
{ Step(input) }
machine outer<const N: u64>(input: u64) -> u64 {
    invoke::<helper>(input)
    machine helper(value: u64) -> u64 { N +% value }
}
const SMALL: u64 = outer::<3u64>(2u64);
const LARGE: u64 = outer::<9u64>(2u64);
machine main() crashes? Trap {
    transition SMALL == 5u64 && LARGE == 11u64 { true -> {}, false -> { crash Trap; }, }
}
"#;

#[test]
fn a_nested_callback_keeps_each_enclosing_constant() {
    program::assert_silent_return(SOURCE);
}

#[test]
fn a_nested_callback_must_satisfy_the_contract_for_its_ordinary_argument() {
    let source = SOURCE.replace(
        "machine helper(value: u64) -> u64 {",
        "machine helper(value: u64) -> u64 requires value == N {",
    );
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("input precondition") && report.contains("helper"),
        "{report}"
    );
}
