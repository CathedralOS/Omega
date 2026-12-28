// End-to-end cases for patterns.md#local-work-and-terminal-dispatch.
use super::program::project;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

fn compilers() -> Vec<PathBuf> {
    let mut paths = vec![PathBuf::from(env!("CARGO_BIN_EXE_omega"))];
    if let Some(path) = std::env::var_os("OMEGA_HOSTED_CLI") {
        paths.push(std::fs::canonicalize(path).expect("resolve OMEGA_HOSTED_CLI"));
    }
    paths
}

fn run(compiler: &Path, source: &str, action: &str) -> Output {
    let scratch = project::stage("terminal-dispatch", &[("main.omg", source)]);
    project::observe_command(
        Command::new(compiler)
            .args([action, "main.omg"])
            .current_dir(scratch.path())
            .stdin(Stdio::null()),
    )
}

fn accepts(source: &str) {
    for compiler in compilers() {
        let output = run(&compiler, source, "--check");
        assert!(output.status.success(), "{compiler:?} {source}\n{output:?}");
    }
}

fn refuses(source: &str, rule: &str) {
    for compiler in compilers() {
        let output = run(&compiler, source, "--check");
        assert_eq!(
            output.status.code(),
            Some(1),
            "{compiler:?} {source}\n{output:?}"
        );
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(
            diagnostic.contains(&format!("[{rule}]")) && diagnostic.contains("main.omg:"),
            "{compiler:?} {source}\n{diagnostic}"
        );
    }
}

#[test]
fn project_imports_report_the_authored_file_once() {
    let main = "use helper.omg; machine main() { |helper|::choose(true); }";
    let helper = "public machine choose(flag: bool8) {
        transition flag { true -> { let local: u32 = 1; finish(local); }, false -> {} }
    } machine finish(value: u32) {}";
    let migrated = helper.replace("{ let local: u32 = 1; finish(local); }", "finish(1)");
    for compiler in compilers() {
        for (dependency, exit, count) in [(helper, 1, 1), (migrated.as_str(), 0, 0)] {
            let scratch = project::stage(
                "dispatch-import",
                &[("main.omg", main), ("helper.omg", dependency)],
            );
            let output = Command::new(&compiler)
                .args(["--check", "main.omg"])
                .current_dir(scratch.path())
                .stdin(Stdio::null())
                .output()
                .expect("check import");
            let diagnostic = String::from_utf8_lossy(&output.stderr);
            assert_eq!(
                output.status.code(),
                Some(exit),
                "{compiler:?} {diagnostic}"
            );
            assert_eq!(
                diagnostic.matches("[transition-arm-block]").count(),
                count,
                "{compiler:?} {diagnostic}"
            );
            assert!(
                count == 0 || diagnostic.contains("helper.omg:"),
                "{compiler:?} {diagnostic}"
            );
        }
    }
}

#[test]
fn named_file_check_does_not_load_imports_and_matches_the_hosted_parser() {
    let compilers = compilers();
    for (body, expected) in [
        (
            "transition { _ -> suspends? blocks? invoke action(input) }",
            None,
        ),
        ("transition { _ -> { crash Abort; } }", None),
        ("let value: u32 = match input { _ -> 3 }; value", None),
        ("match input { _ -> 3 }", Some("terminal-match")),
        (
            "transition { _ -> invoke (callee())(input) }",
            Some("transition-argument-call"),
        ),
        (
            "transition { _ -> { work(); crash Abort; } }",
            Some("transition-arm-block"),
        ),
        (
            "transition { _ -> 1 +% call() }",
            Some("transition-result-call"),
        ),
    ] {
        let source = format!("use missing.omg; machine example() -> u32 {{ {body} }}");
        let scratch = project::stage("dispatch-parse", &[("input.omg", &source)]);
        for compiler in &compilers {
            let output = Command::new(compiler)
                .args(["source", "parse", "input.omg"])
                .current_dir(scratch.path())
                .stdin(Stdio::null())
                .output()
                .expect("parse source");
            assert_eq!(
                output.status.code(),
                Some(i32::from(expected.is_some())),
                "{compiler:?} {body} {output:?}"
            );
            if let Some(rule) = expected {
                let diagnostic = String::from_utf8_lossy(&output.stderr);
                assert!(
                    diagnostic.contains(&format!("[{rule}]")) && diagnostic.contains("input.omg:"),
                    "{compiler:?} {body} {diagnostic}"
                );
            }
        }
    }
}

#[test]
fn former_policy_overrides_cannot_enable_legacy_dispatch() {
    let source = "machine main() { transition ready() { true -> {}, false -> {} } } machine ready() -> bool8 { true }";
    let scratch = project::stage("dispatch-unconditional", &[("main.omg", source)]);
    for compiler in compilers() {
        for old_setting in ["observe", "warn"] {
            for args in [
                &["--check", "main.omg"][..],
                &["source", "parse", "main.omg"],
            ] {
                let output = Command::new(&compiler)
                    .env("OMEGA_DISPATCH_POLICY", old_setting)
                    .args(args)
                    .current_dir(scratch.path())
                    .stdin(Stdio::null())
                    .output()
                    .expect("check with a stale environment setting");
                let diagnostic = String::from_utf8_lossy(&output.stderr);
                assert_eq!(
                    output.status.code(),
                    Some(1),
                    "{compiler:?} {args:?} {diagnostic}"
                );
                assert_eq!(
                    diagnostic.matches("[transition-subject-call]").count(),
                    1,
                    "{diagnostic}"
                );
                assert!(diagnostic.contains("main.omg:"), "{diagnostic}");
            }
        }
    }
    refuses(source, "transition-subject-call");
    accepts(&source.replace(
        "transition ready()",
        "let ok: bool8 = ready(); transition ok",
    ));
}

#[test]
fn only_local_matches_rejoin() {
    let program =
        |body: &str| format!("machine test(flag: bool8) -> u32 {{ {body} }} machine main() {{}}");
    accepts(&program(
        "let value: u32 = match flag { true -> { let first: u32 = 3; first }, false -> 4 }; value",
    ));
    refuses(
        &program("(match flag { true -> 3, false -> 4 })"),
        "terminal-match",
    );
    refuses(
        &program(
            "let value: u32 = match flag { true -> { transition { _ -> 3 } }, false -> 4 }; value",
        ),
        "transition-in-match",
    );
    refuses(
        &program("transition { _ -> 3 } 4"),
        "nonterminal-transition",
    );
    refuses(
        &program("transition { _ -> { let value: u32 = 3; value } }"),
        "transition-arm-block",
    );
    refuses(
        &program("transition { _ -> match flag { true -> 1, false -> 2 } }"),
        "transition-nested-dispatch",
    );
}

#[test]
fn hidden_calls_are_checked_even_before_constant_folding() {
    let program = |body: &str| {
        format!(
            "data Pair {{ value: u32; }}
        machine number() -> u32 {{ 1 }}
        machine pair(value: u32) -> Pair {{ Pair {{ value: value }} }}
        machine test() -> Pair {{ {body} }} machine main() {{}}"
        )
    };
    accepts(&program(
        "let value: u32 = number(); transition { _ -> pair(value) }",
    ));
    refuses(
        &program("transition { false && number() == 0 -> pair(1), _ -> pair(2) }"),
        "transition-guard-call",
    );
    refuses(
        &program("transition { _ -> Pair { value: number() } }"),
        "transition-result-call",
    );
    refuses(
        &program("transition { _ -> pair(1 +% number()) }"),
        "transition-argument-call",
    );
    refuses(
        &program("transition { _ -> pair([1u32, 2u32][number()]) }"),
        "transition-argument-call",
    );
}

#[test]
fn operator_selection_distinguishes_builtins_and_declared_machines() {
    let source = r"
domain u32::Distance;
machine + Distance::add(left: u32 in Distance, right: u32 in Distance) -> u32 in Distance {
    ((left as -Distance) +% (right as -Distance)) as +Distance
}
machine sum(left: u32 in Distance, right: u32 in Distance) -> u32 in Distance {
    transition { _ -> left + right }
}
machine main() {}
";
    accepts(&source.replace("transition { _ -> left + right }", "left + right"));
    accepts(&source.replace(
        "transition { _ -> left + right }",
        "let value: u32 in Distance = left + right; transition { _ -> value }",
    ));
    refuses(source, "transition-operator-call");
}

#[test]
fn branch_effects_suspending_calls_and_tail_cycles_agree() {
    let source = r"
data Read = machine(value: u64) -> u64 reaches none suspends?;
machine read(value: u64) -> u64 { value }
machine forward(selected: Read, value: u64) -> u64 invokes selected suspends? {
    transition { _ -> suspends? invoke selected(value) }
}
machine tick(count: @mutable u32) -> bool8 {
    $count = $count +% 1u32;
    true
}
machine choose(ready: bool8, count: @mutable u32) -> bool8 {
    transition ready {
        true -> tick(count),
        false -> false
    }
}
machine cycle(remaining: u32) -> bool8 terminates by remaining {
    transition remaining == 0 {
        true -> true,
        false -> cycle(remaining - 1)
    }
}
machine main() crashes? Trap suspends? {
    let selected: Read = read;
    let answer: u64 = suspends? forward(selected, 31u64);
    mutable count: u32 = 0;
    let first: bool8 = choose(false, @mutable count);
    let second: bool8 = choose(true, @mutable count);
    let valid: bool8 = match second {
        true -> {
            let once: bool8 = count == 1;
            match once { true -> !first, false -> false }
        },
        false -> false
    };
    let finished: bool8 = cycle(100000);
    transition answer == 31u64 && valid && finished {
        true -> {},
        false -> { crash Trap; }
    }
}
";
    for action in ["run", "build"] {
        let output = run(Path::new(env!("CARGO_BIN_EXE_omega")), source, action);
        assert!(output.status.success(), "{action}: {output:?}");
        assert!(
            output.stdout.is_empty() && output.stderr.is_empty(),
            "{action}: {output:?}"
        );
    }
    refuses(
        &source
            .replace("let answer: u64 = suspends? forward(selected, 31u64);", "")
            .replace(
                "transition answer == 31u64",
                "transition suspends? forward(selected, 31u64) == 31u64",
            ),
        "transition-subject-call",
    );
}

#[test]
fn tail_cycles_require_an_unchanged_continuation() {
    let source = r"
machine count(n: u32, total: @mutable u32) terminates by n {
    match n == 0 {
        true -> {},
        false -> {
            $total = $total +% 1;
            count(n - 1, total)
        }
    };
}
machine step(n: u32) -> u32 terminates by n {
    let value: u32 = match n > 0 {
        true -> { let next: u32 = n - 1; step(next) },
        false -> 41
    };
    value
}
machine main() crashes? Trap {
    mutable total: u32 = 0;
    count(100000, @mutable total);
    let result: u32 = step(total);
    transition total == 100000 && result == 41 {
        true -> {},
        false -> { crash Trap; }
    }
}
";
    for compiler in compilers() {
        for action in ["run", "build"] {
            let output = run(&compiler, source, action);
            assert!(output.status.success(), "{compiler:?} {action}: {output:?}");
        }
        for (machine, invalid) in [
            ("step", source.replace("    value\n", "    value +% 1\n")),
            (
                "count",
                source.replace("    };\n}", "    };\n    $total = 0;\n}"),
            ),
        ] {
            let output = run(&compiler, &invalid, "--check");
            let diagnostic = String::from_utf8_lossy(&output.stderr);
            assert_eq!(output.status.code(), Some(1), "{diagnostic}");
            if compiler == Path::new(env!("CARGO_BIN_EXE_omega")) {
                assert!(
                    diagnostic.contains("recursion outside a terminal position"),
                    "{diagnostic}"
                );
            } else {
                // The hosted checker reports non-tail edges as an unproved
                // cycle. Require the refusal to name the changed machine.
                let refusal = format!("CHECK_REFUSAL_UNRANKED_CYCLE (machine `{machine}`)");
                assert!(diagnostic.contains(&refusal), "{diagnostic}");
            }
        }
    }
}

#[test]
fn single_subject_patterns_preserve_guard_order() {
    super::program::assert_silent_return(
        r#"
data Command [copy] { case Inspect; case Run(input: u32); case Invalid; }

machine choose(command: Command, allowed: bool8) -> u32 {
    transition command {
        Command::Inspect if allowed -> 1,
        Command::Inspect -> 2,
        Command::Run { input } if input > 3 -> 3,
        _ -> 4
    }
}

machine fallback(command: Command, allowed: bool8) -> u32 {
    transition command {
        Command::Inspect -> 1,
        _ if allowed -> 2,
        Command::Run { input } -> input,
        _ -> 0
    }
}

machine flag(value: bool8, allowed: bool8) -> u32 {
    transition value {
        true if allowed -> 1,
        false if allowed -> 2,
        _ -> 3
    }
}

machine number(value: u32, allowed: bool8) -> u32 {
    transition value {
        4 if allowed -> 1,
        4 -> 2,
        _ -> 3
    }
}

machine main()
    crashes? Trap
{
    let run: Command = Command::Run { input: 7 };
    let tagged: bool8 = choose(Command::Inspect, true) == 1 && choose(Command::Inspect, false) == 2;
    let payload: bool8 = choose(run, false) == 3 && choose(Command::Invalid, true) == 4;
    let earlier: bool8 = fallback(Command::Inspect, true) == 1 && fallback(run, false) == 7;
    let later: bool8 = fallback(run, true) == 2 && fallback(Command::Invalid, false) == 0;
    let flags: bool8 = flag(true, false) == 3 && flag(false, true) == 2 && flag(false, false) == 3;
    let numbers: bool8 = number(4, false) == 2 && number(4, true) == 1 && number(5, true) == 3;
    transition tagged && payload && earlier && later && flags && numbers {
        true -> {},
        false -> { crash Trap; }
    }
}
"#,
    );
}

#[test]
fn a_case_guard_supplies_the_index_bound_to_its_target() {
    accepts(
        r#"
public data Command [copy] { case Inspect; case Invalid; }
public machine receive(command: Command, bytes: @[u8], n: u64) -> u8 {
    transition command {
        Command::Inspect if n < bytes.length -> bytes[n],
        _ -> 0u8
    }
}
"#,
    );
}
