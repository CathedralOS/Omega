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

#[test]
fn compiles_and_runs_deeply_nested_source_and_diagnostics_on_ordinary_worker_stacks() {
    let dir = TemporaryDirectory::create("compile-deep-ordinary-stack", false).unwrap();
    let run_omega = |args: &[&str], path: &std::path::Path| {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(args)
            .arg(path)
            .output()
            .unwrap()
    };

    let deep_type = dir.path().join("deep_type.omg");
    let nested_type = format!("{}u8{}", "[".repeat(1000), "]".repeat(1000));
    fs::write(
        &deep_type,
        format!("data Deep {{ value: {nested_type} }}\nmachine main() {{}}\n"),
    )
    .unwrap();
    let out = run_omega(&["--check"], &deep_type);
    assert!(
        out.status.success(),
        "1,000-level nested type must check on ordinary worker stack: {out:?}"
    );
    let out = run_omega(&["run"], &deep_type);
    assert!(
        out.status.success(),
        "1,000-level nested type must run in Psi on ordinary worker stack: {out:?}"
    );

    let deep_add = dir.path().join("deep_add.omg");
    let mut nested_add = String::from("0");
    for _ in 0..1000 {
        nested_add = format!("({nested_add} + 1)");
    }
    fs::write(
        &deep_add,
        format!("machine main() {{\n    let x: u64 = {nested_add};\n}}\n"),
    )
    .unwrap();
    let out = run_omega(&["run"], &deep_add);
    assert!(
        out.status.success(),
        "1,000-level nested arithmetic must compile and run on ordinary worker stack: {out:?}"
    );

    let too_deep_expr = dir.path().join("too_deep_expr.omg");
    let bad_expr = format!("{}1{}", "(".repeat(1030), ")".repeat(1030));
    fs::write(
        &too_deep_expr,
        format!("machine main() {{\n    let x: u64 = {bad_expr};\n}}\n"),
    )
    .unwrap();
    let out = run_omega(&["--check"], &too_deep_expr);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(
        stderr.contains("nesting is too deep"),
        "expected depth diagnostic for deep expression, got: {stderr}"
    );

    let too_deep_type = dir.path().join("too_deep_type.omg");
    let bad_type = format!("{}u8{}", "[".repeat(1030), "]".repeat(1030));
    fs::write(
        &too_deep_type,
        format!("data TooDeep {{ value: {bad_type} }}\nmachine main() {{}}\n"),
    )
    .unwrap();
    let out = run_omega(&["--check"], &too_deep_type);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(
        stderr.contains("nesting is too deep"),
        "expected depth diagnostic for deep type, got: {stderr}"
    );
}

#[test]
fn compiles_and_diagnoses_deep_typed_binary_chains_on_ordinary_worker_stacks() {
    let dir = TemporaryDirectory::create("compile-deep-typed-chain", false).unwrap();
    let chain = format!("0i32{}", " + 1".repeat(250));

    let accepted_dir = dir.path().join("accepted");
    fs::create_dir_all(&accepted_dir).unwrap();
    let accepted = accepted_dir.join("main.omg");
    fs::write(
        &accepted,
        format!(
            "machine main() {{\n    let x: i32 = {chain};\n    let _ok: bool = x == 250;\n}}\n"
        ),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["run", "main.omg"])
        .current_dir(&accepted_dir)
        .stdin(std::process::Stdio::null())
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "250-deep typed binary chain must compile, prove, and run on ordinary worker stacks: {output:?}"
    );

    let rejected_dir = dir.path().join("rejected");
    fs::create_dir_all(&rejected_dir).unwrap();
    let rejected = rejected_dir.join("main.omg");
    fs::write(
        &rejected,
        format!("machine main() {{\n    let _x: i32 = {chain} + true;\n}}\n"),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["--check", "main.omg"])
        .current_dir(&rejected_dir)
        .stdin(std::process::Stdio::null())
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(1),
        "250-deep invalid typed binary chain must report a diagnostic without stack overflow: {output:?}"
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !stderr.trim().is_empty(),
        "expected diagnostic on stderr for invalid 250-deep typed binary chain"
    );
}
