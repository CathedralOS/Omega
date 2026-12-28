// We verify `omega source parse` byte-location diagnostics, deep-nesting stack
// bounds, and byte-for-byte parity with the hosted Omega CLI when `OMEGA_HOSTED_CLI` is set.
use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::process::Command;

#[test]
fn parses_the_whole_file_without_loading_imports_and_reports_byte_locations() {
    let directory = TemporaryDirectory::create("source-parse", false).unwrap();
    let run = |arguments: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["source", "parse"])
            .args(arguments)
            .current_dir(directory.path())
            .output()
            .unwrap()
    };
    let file = directory.path().join("-sample.omg");
    let arguments = ["--", "-sample.omg"];
    let valid = "use {absent}/unavailable.omg;\n";
    fs::write(&file, valid).unwrap();
    let parsed = run(&arguments);
    assert!(parsed.status.success(), "{parsed:?}");
    assert!(parsed.stdout.is_empty() && parsed.stderr.is_empty());

    for (invalid_source, line, column, start, end) in [
        ("machine", 2, 8, valid.len() + 7, valid.len() + 7),
        ("/*é*/ `", 2, 7, valid.len() + 7, valid.len() + 8),
    ] {
        fs::write(&file, format!("{valid}{invalid_source}")).unwrap();
        let refused = run(&arguments);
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
    let invalid = run(&arguments);
    assert_eq!(invalid.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&invalid.stderr)
            .contains("-sample.omg:2:1: invalid UTF-8 (bytes 3..4)")
    );
    fs::remove_file(file).unwrap();
    let missing = run(&arguments);
    assert_eq!(missing.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&missing.stderr).contains("-sample.omg"));
    for invalid in [&[][..], &["-sample.omg"], &["--"], &["a.omg", "b.omg"]] {
        assert_eq!(run(invalid).status.code(), Some(2), "{invalid:?}");
    }
}

#[test]
fn parses_deeply_nested_types_and_expressions_on_the_default_main_stack() {
    let directory = TemporaryDirectory::create("source-parse-deep", false).unwrap();
    let run = |path: &std::path::Path| {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["source", "parse"])
            .arg(path)
            .output()
            .unwrap()
    };

    let accepted = directory.path().join("accepted.omg");
    let accepted_type = format!("{}u8{}", "[".repeat(1000), "]".repeat(1000));
    let accepted_expression = format!("{}1{}", "(".repeat(1000), ")".repeat(1000));
    fs::write(
        &accepted,
        format!("data Deep {{ value: {accepted_type} }}\nconst X: u64 = {accepted_expression};\n"),
    )
    .unwrap();
    let output = run(&accepted);
    assert!(
        output.status.success(),
        "1,000-level nested source must parse on the default main stack: {output:?}"
    );

    let rejected = directory.path().join("rejected.omg");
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
    let directory = TemporaryDirectory::create("compile-deep-ordinary-stack", false).unwrap();
    let run_omega = |arguments: &[&str], path: &std::path::Path| {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(arguments)
            .arg(path)
            .output()
            .unwrap()
    };

    let deep_type = directory.path().join("deep_type.omg");
    let nested_type = format!("{}u8{}", "[".repeat(1000), "]".repeat(1000));
    fs::write(
        &deep_type,
        format!("data Deep {{ value: {nested_type} }}\nmachine main() {{}}\n"),
    )
    .unwrap();
    let command_output = run_omega(&["--check"], &deep_type);
    assert!(
        command_output.status.success(),
        "1,000-level nested type must check on ordinary worker stack: {command_output:?}"
    );
    let command_output = run_omega(&["run"], &deep_type);
    assert!(
        command_output.status.success(),
        "1,000-level nested type must run in Psi on ordinary worker stack: {command_output:?}"
    );

    let deep_add = directory.path().join("deep_add.omg");
    let mut nested_add = String::from("0");
    for _ in 0..1000 {
        nested_add = format!("({nested_add} + 1)");
    }
    fs::write(
        &deep_add,
        format!("machine main() {{\n    let x: u64 = {nested_add};\n}}\n"),
    )
    .unwrap();
    let command_output = run_omega(&["run"], &deep_add);
    assert!(
        command_output.status.success(),
        "1,000-level nested arithmetic must compile and run on ordinary worker stack: {command_output:?}"
    );

    let too_deep_expression = directory.path().join("too_deep_expr.omg");
    let bad_expression = format!("{}1{}", "(".repeat(1030), ")".repeat(1030));
    fs::write(
        &too_deep_expression,
        format!("machine main() {{\n    let x: u64 = {bad_expression};\n}}\n"),
    )
    .unwrap();
    let command_output = run_omega(&["--check"], &too_deep_expression);
    assert_eq!(command_output.status.code(), Some(1), "{command_output:?}");
    let stderr = String::from_utf8(command_output.stderr).unwrap();
    assert!(
        stderr.contains("nesting is too deep"),
        "expected depth diagnostic for deep expression, got: {stderr}"
    );

    let too_deep_type = directory.path().join("too_deep_type.omg");
    let bad_type = format!("{}u8{}", "[".repeat(1030), "]".repeat(1030));
    fs::write(
        &too_deep_type,
        format!("data TooDeep {{ value: {bad_type} }}\nmachine main() {{}}\n"),
    )
    .unwrap();
    let command_output = run_omega(&["--check"], &too_deep_type);
    assert_eq!(command_output.status.code(), Some(1), "{command_output:?}");
    let stderr = String::from_utf8(command_output.stderr).unwrap();
    assert!(
        stderr.contains("nesting is too deep"),
        "expected depth diagnostic for deep type, got: {stderr}"
    );
}

#[test]
fn compiles_and_diagnoses_deep_typed_binary_chains_on_ordinary_worker_stacks() {
    let directory = TemporaryDirectory::create("compile-deep-typed-chain", false).unwrap();
    let chain = format!("0i32{}", " + 1".repeat(250));

    let accepted_directory = directory.path().join("accepted");
    fs::create_dir_all(&accepted_directory).unwrap();
    let accepted = accepted_directory.join("main.omg");
    fs::write(
        &accepted,
        format!(
            "machine main() {{\n    let x: i32 = {chain};\n    let _ok: bool8 = x == 250;\n}}\n"
        ),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["run", "main.omg"])
        .current_dir(&accepted_directory)
        .stdin(std::process::Stdio::null())
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "250-deep typed binary chain must compile, prove, and run on ordinary worker stacks: {output:?}"
    );

    let rejected_directory = directory.path().join("rejected");
    fs::create_dir_all(&rejected_directory).unwrap();
    let rejected = rejected_directory.join("main.omg");
    fs::write(
        &rejected,
        format!("machine main() {{\n    let _x: i32 = {chain} + true;\n}}\n"),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["--check", "main.omg"])
        .current_dir(&rejected_directory)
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

// Set OMEGA_HOSTED_CLI to the native build of source/application/build.omg.
// Give both parsers the same file name so locations and diagnostics compare
// byte for byte. The Rust CLI must satisfy the expected outcome independently.
fn parser_comparison() -> impl Fn(&str, Option<&str>) {
    let directory = TemporaryDirectory::create("source-parse-comparison", false).unwrap();
    let hosted = std::env::var_os("OMEGA_HOSTED_CLI")
        .map(fs::canonicalize)
        .transpose()
        .expect("resolve OMEGA_HOSTED_CLI");
    move |source, diagnostic| {
        let path = directory.path().join("input.omg");
        let run = |compiler: &std::path::Path| {
            Command::new(compiler)
                .args(["source", "parse"])
                .arg(&path)
                .output()
                .unwrap()
        };
        fs::write(&path, source).unwrap();
        let reference = run(std::path::Path::new(env!("CARGO_BIN_EXE_omega")));
        assert_eq!(
            reference.status.code(),
            Some(i32::from(diagnostic.is_some())),
            "{source}: {reference:?}"
        );
        assert!(reference.stdout.is_empty(), "{source}: {reference:?}");
        if let Some(message) = diagnostic {
            let stderr = String::from_utf8_lossy(&reference.stderr);
            assert!(stderr.contains(message), "{source}: {stderr}");
            assert!(stderr.contains("(bytes "), "{source}: {stderr}");
        } else {
            assert!(reference.stderr.is_empty(), "{source}: {reference:?}");
        }
        if let Some(compiler) = hosted.as_deref() {
            let actual = run(compiler);
            assert_eq!(actual, reference, "{source}");
        }
    }
}

#[test]
fn generic_declarations_and_diagnostics_match_the_hosted_cli() {
    let compare = parser_comparison();
    for source in [
        "data A<'a, T [copy], const N: u64, some U> { value: T; } data B<T> = T;",
        "machine f<'a, T, N: u32, const F: machine>(v: T) -> T { v }",
        "trait T<A> { machine run<B>(x: B,) -> B { x } machine read() -> A; }",
        "boundary trait T<A> { machine write(x: A) reaches none; }",
        "use x.omg; trait T<const P: |x|::Key> { machine f<'a, U>(); }",
        "data A<T> = Vec<T>; data B<T> = A<T>;",
    ] {
        compare(source, None);
    }
    for (source, message) in [
        ("data D<'a, a> {}", "duplicate generic parameter `a`"),
        (
            "trait T { machine f<T,'a>(); }",
            "lifetime parameters precede",
        ),
        ("machine f<T,>() {}", "expected identifier"),
        ("machine f<some T>() {}", "belongs to a data declaration"),
        ("data A<some T> = T;", "cannot introduce a `some` binder"),
        ("machine f<proposition R>() {}", "expected"),
        ("trait T<machine F> {}", "typed static parameter"),
        ("data A<T [copy, linear]> {}", "mutually exclusive"),
        ("machine f<const F: machine()>() {}", "callable signature"),
        ("machine f<T satisfies Ord<T>>() {}", "was removed"),
        ("machine f<T: U satisfies Ord>() {}", "no data subject"),
    ] {
        compare(source, Some(message));
    }
}

#[test]
fn callable_aliases_and_stack_demands_match_the_hosted_cli() {
    let compare = parser_comparison();
    for source in [
        "data F = machine();",
        "public data Visit<T> = machine<K>(ctx: @mutable T, key: @K) -> bool8 crashes? Trap;",
        "data F = machine() requires true; trait T { machine f(); }",
        "boundary machine wait() stack /* limit */ 32 bytes reaches none;",
        "boundary trait T { machine get() reaches none stack 32 bytes; }",
    ] {
        compare(source, None);
    }
    for (source, message) in [
        ("data F = machine;", "parameter list of a callable alias"),
        (
            "data F = machine(x: T)",
            "after the callable alias signature",
        ),
        (
            "data F = machine() terminates by n;",
            "bodyless requirement",
        ),
        (
            "data F = machine() reaches <= Bound;",
            "structural machine parameter",
        ),
        (
            "data F = machine() stack 32 bytes;",
            "bodyless foreign boundary",
        ),
        (
            "machine f() stack 8 bytes;",
            "allowed only on a `boundary machine`",
        ),
        (
            "machine f() stack 8 bytes {}",
            "only on a bodyless boundary",
        ),
        ("boundary machine f() stack 0 bytes;", "positive byte count"),
        (
            "boundary machine f() stack 8 bytes stack 16 bytes;",
            "duplicate `stack",
        ),
    ] {
        compare(source, Some(message));
    }
}

#[test]
fn native_callback_parameters_match_the_hosted_cli() {
    let compare = parser_comparison();
    compare(
        "boundary trait IO { machine install<const Entry: Worker::run>(v: u64, native callback run from Entry, r: u8, native callback wake from Entry,) reaches none; }",
        None,
    );
    compare("machine f(native: u64) {}", None);
    for (source, message) in [
        (
            "trait IO { machine f(native callback x from F); }",
            "only on a bodyless boundary-trait requirement",
        ),
        (
            "boundary trait IO { machine f(native callback x from F) reaches none {} }",
            "only on a bodyless boundary-trait requirement",
        ),
        (
            "boundary trait IO { machine f(native callback x from F, native callback x from G) reaches none; }",
            "native callback parameter `x` is declared more than once",
        ),
        (
            "boundary trait IO { machine f(native x from F) reaches none; }",
            "expected `callback`",
        ),
        (
            "boundary trait IO { machine f(native callback x F) reaches none; }",
            "expected `from`",
        ),
        (
            "boundary trait IO { machine f(native callback x from) reaches none; }",
            "expected identifier",
        ),
        (
            "boundary trait IO { machine f(native callback x from F); }",
            "must declare an explicit `reaches` clause",
        ),
    ] {
        compare(source, Some(message));
    }
}

#[test]
fn expression_syntax_and_diagnostics_match_the_hosted_cli() {
    let compare = parser_comparison();

    for source in [
        "machine f() { (a < b) == c || d && e }",
        "machine f() { x.y = (a + b).c * d.e; }",
        "machine f() { a.b[1 + 2..=n * 3][..] }",
        "machine f() { [1, [2, 3], utf16\"X\", []] }",
        "machine f() { 1.e0; .5E+2f32; 0xFF_0au64 }",
        "data Buffer = [u8; (N + 1) * 2];",
        "data Length = [u8; [1, 2][0]];",
    ] {
        compare(source, None);
    }
    compare(&format!("data Big = [u8; {}u8];", "1".repeat(4096)), None);
    for compound_assignment_operator in ["+=", "-=", "*=", "/=", "%="] {
        compare(
            &format!("machine f() {{ a.b[i.x] {compound_assignment_operator} 2 * 3; }}"),
            None,
        );
        compare(
            &format!("machine f() {{ a[i + 1] {compound_assignment_operator} ; }}"),
            Some("compound assignment target must be a place"),
        );
    }
    for policy_operator in ["+%", "-|", "*!", "/%", "%|", "<<!", ">>%", ">>|", ">>!"] {
        compare(&format!("machine f() {{ x {policy_operator} 2 }}"), None);
        compare(
            &format!("data Buffer = [u8; (n {policy_operator} 1)];"),
            Some(&format!("the policy operator `{policy_operator}`")),
        );
    }
    for (source, message) in [
        ("machine f() { a < b + c == d }", "cannot be chained"),
        ("machine f() { f<T>(x) }", "generic call"),
        ("machine f() { a > > b }", "expected expression"),
        ("machine f() { [1, 2][1..=] }", "requires an end expression"),
        ("machine f() { a.b + c. }", "expected identifier"),
        ("machine f() { a[1] *= ; }", "expected expression"),
        ("machine f() { x += y }", "expected `;`"),
    ] {
        compare(source, Some(message));
    }
}
