// Tests disjunctive mixed-width order premises where either branch establishes
// the callee's strict order requirement and dropping one bound refuses the call.

use super::program;

const SOURCE: &str = r#"machine require_order(low: i8, high: i32) requires low < high {}
machine chain(low: i8, first: u16, second: u32, high: i32)
requires low < first || low < second
requires first <= high
requires second <= high
{
    require_order(low, high);
}
machine main() { chain(1i8, 2u16, 3u32, 4i32); }
"#;

#[test]
fn each_disjunct_proves_the_mixed_order() {
    program::assert_silent_return(SOURCE);
}

#[test]
fn an_unbounded_alternative_refuses_the_call() {
    let weaker = SOURCE.replace("requires second <= high\n", "");
    let (output, report) = program::invoke(&weaker, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("require_order") && report.contains("main.omg:6:5"),
        "{report}"
    );
}
