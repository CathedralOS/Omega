// We test that `reflect::callable` resolves a single diamond-inherited boundary
// requirement and refuses overloaded requirements.

#[path = "../../support/program.rs"]
mod program;

#[test]
fn a_reflected_requirement_selects_one_inherited_declaration() {
    let source = r#"
        use {omega}/language/core/types/reflect.omg;
        boundary trait Base { machine tick() reaches none; }
        boundary trait Left: Base {}
        boundary trait Right: Base {}
        boundary trait Timer: Left + Right {}
        machine main() {
            let selected: |reflect|::CallableInfo = |reflect|::callable(Timer::tick);
        }
    "#;
    program::assert_silent_return(source);

    let overloaded = source.replace(
        "machine tick()",
        "machine tick(value: u8) reaches none; machine tick()",
    );
    let (output, report) = program::invoke(&overloaded, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("must name one exact requirement"),
        "{report}"
    );
}
