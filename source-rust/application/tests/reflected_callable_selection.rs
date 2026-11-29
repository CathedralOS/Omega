#[path = "support/program.rs"]
mod program;
mod support;

#[test]
fn a_reflected_requirement_selects_one_inherited_declaration() {
    let source = r#"
        use {omega}/language/core/reflect/reflect.omg;
        boundary trait Base { machine tick() reaches none crashes none; }
        boundary trait Left: Base {}
        boundary trait Right: Base {}
        boundary trait Timer: Left + Right {}
        machine main() {
            let selected: |reflect|::CallableInfo = |reflect|::callable(Timer::tick);
        }
    "#;
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(output.status.success(), "{report}");

    let overloaded = source.replace(
        "machine tick()",
        "machine tick(value: u8) reaches none crashes none; machine tick()",
    );
    let (output, report) = program::invoke(&overloaded, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("must name one exact requirement"),
        "{report}"
    );
}
