//! The syntax-only command reads exactly the named file, including errors at its end.
use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::process::Command;

#[test]
fn parses_the_whole_file_without_loading_imports_and_reports_byte_locations() {
    let dir = TemporaryDirectory::create("source-parse", false).unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["source", "parse"])
            .args(args)
            .current_dir(dir.path())
            .output()
            .unwrap()
    };
    let file = dir.path().join("-sample.omg");
    let args = ["--", "-sample.omg"];
    let valid = "use {absent}/unavailable.omg;\n";
    fs::write(&file, valid).unwrap();
    let parsed = run(&args);
    assert!(parsed.status.success(), "{parsed:?}");
    assert!(parsed.stdout.is_empty() && parsed.stderr.is_empty());

    for (bad, line, column, start, end) in [
        ("machine", 2, 8, valid.len() + 7, valid.len() + 7),
        ("/*é*/ `", 2, 8, valid.len() + 7, valid.len() + 8),
    ] {
        fs::write(&file, format!("{valid}{bad}")).unwrap();
        let refused = run(&args);
        assert_eq!(refused.status.code(), Some(1), "{refused:?}");
        let stderr = String::from_utf8(refused.stderr).unwrap();
        assert!(
            stderr.contains(&format!("-sample.omg:{line}:{column}:")),
            "{stderr}"
        );
        assert!(
            stderr.contains(&format!("bytes {start}..{end}")),
            "{stderr}"
        );
    }
    fs::write(&file, b"//\n\xff").unwrap();
    let invalid = run(&args);
    assert_eq!(invalid.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&invalid.stderr)
            .contains("-sample.omg:2:1: invalid UTF-8 (bytes 3..4)")
    );
    fs::remove_file(file).unwrap();
    let missing = run(&args);
    assert_eq!(missing.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&missing.stderr).contains("-sample.omg"));
    for invalid in [&[][..], &["-sample.omg"], &["--"], &["a.omg", "b.omg"]] {
        assert_eq!(run(invalid).status.code(), Some(2), "{invalid:?}");
    }
}

#[test]
fn parses_deeply_nested_types_and_expressions_on_the_default_main_stack() {
    let dir = TemporaryDirectory::create("source-parse-deep", false).unwrap();
    let run = |path: &std::path::Path| {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["source", "parse"])
            .arg(path)
            .output()
            .unwrap()
    };

    let accepted = dir.path().join("accepted.omg");
    let accepted_type = format!("{}u8{}", "[".repeat(1000), "]".repeat(1000));
    let accepted_expr = format!("{}1{}", "(".repeat(1000), ")".repeat(1000));
    fs::write(
        &accepted,
        format!("data Deep {{ value: {accepted_type} }}\nconst X: u64 = {accepted_expr};\n"),
    )
    .unwrap();
    let output = run(&accepted);
    assert!(
        output.status.success(),
        "1,000-level nested source must parse on the default main stack: {output:?}"
    );

    let rejected = dir.path().join("rejected.omg");
    let rejected_type = format!("{}u8{}", "[".repeat(1030), "]".repeat(1030));
    fs::write(
        &rejected,
        format!("data TooDeep {{ value: {rejected_type} }}\n"),
    )
    .unwrap();
    let output = run(&rejected);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(
        stderr.contains("nesting is too deep"),
        "expected depth diagnostic on default main stack, got: {stderr}"
    );
}
