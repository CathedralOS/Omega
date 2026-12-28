// End-to-end checks that `--target` narrows realization only and never skips checking entry contracts or provider cycles on other authored Build rows.

#[path = "../../support/project.rs"]
mod project;
#[path = "../../support/mod.rs"]
mod support;

const FIXTURE: &str = "source-rust/subsystems/compiler/tests/fixtures/build/fail/program_entry_unestablished_requires";

/// `omega --check --target <target>` over a `build.omg` and `main.omg`.
/// Returns whether it succeeded and what it printed.
fn check(target: &str, build: &str, main_source: &str) -> (bool, String) {
    let scratch = project::stage(
        "entry-rows-every-target",
        &[("main.omg", main_source), ("build.omg", build)],
    );
    let output = project::omega(
        scratch.path(),
        &[
            "--check",
            "--target",
            target,
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    let mut text = String::from_utf8_lossy(&output.stdout).into_owned();
    text.push_str(&String::from_utf8_lossy(&output.stderr));
    (output.status.success(), text)
}

/// The fixture's `build.omg` rewritten by `edit`, and its `main.omg`.
fn check_fixture(target: &str, edit: impl Fn(String) -> String) -> (bool, String) {
    let fixture = support::repository_root().join(FIXTURE);
    let build = std::fs::read_to_string(fixture.join("build.omg")).unwrap();
    let main_source = std::fs::read_to_string(fixture.join("main.omg")).unwrap();
    check(target, &edit(build), &main_source)
}

// Per `wiki/spec/build/configuration.md` ("Multi-target compilation"), an
// explicit `--target` narrows realization only and never narrows checking:
// the fixture binds `launch` (precondition `false`) for Linux and macOS and a
// provable entry for Windows, so checking Windows alone must still refuse it.
#[test]
fn a_row_for_another_target_is_checked() {
    let expected = std::fs::read_to_string(
        support::repository_root()
            .join(FIXTURE)
            .join("expected.txt"),
    )
    .unwrap();
    let expected = expected.lines().next().unwrap();
    for target in ["windows_x86_64", "linux_x86_64"] {
        let (success, text) = check_fixture(target, |build| build);
        assert!(
            !success,
            "{target}: the Linux and macOS rows bind `launch`\n{text}"
        );
        assert!(text.contains(expected), "{target}: {text}");
    }
}

#[test]
fn every_row_with_a_provable_entry_checks() {
    // The twin binds the provable entry for every target.
    let (success, text) = check_fixture("windows_x86_64", |build| {
        let provable = build.replace("|app|::launch);", "|app|::other);");
        assert_ne!(provable, build, "the fixture binds `launch`");
        provable
    });
    assert!(success, "{text}");
}

/// An inactive Alpha entry still owes its source contract.
#[test]
fn an_alpha_entry_owes_its_precondition_during_linux_checking() {
    let build = "use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: \"alpha_entry\" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, alpha_bootstrap::ProgramEntry, |app|::launch);
}";
    for established in [true, false] {
        let main_source =
            format!("machine main() {{}} machine launch() requires {established} {{}}");
        let (success, text) = check("linux_x86_64", build, &main_source);
        assert_eq!(success, established, "{text}");
        if !established {
            assert!(
                text.contains("cannot prove requires contract for call launch"),
                "{text}"
            );
        }
    }
}

#[test]
fn a_qualified_selection_does_not_take_a_free_machine_signature() {
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "provider" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::Supply, |app|::Local>(builder, linux_x86_64);
}
machine select_provider(source: @[u8]) {}
"#;
    let main_source = r#"data Reply { value: u64; }
boundary trait Supply { machine probe() -> u64 reaches none; }
Local satisfies Supply {
    machine probe() -> u64 reaches none {
        let result: Reply = Reply { value: opened() };
        result.value
        machine opened() -> u64 { 7u64 }
    }
}
machine main() {}
"#;
    let (success, text) = check("linux_x86_64", build, main_source);
    assert!(success, "{text}");
}

const CYCLE_BUILD: &str = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "row_provider_cycle" };
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::Source, |app|::WindowsSource>(builder, windows_x86_64);
    Build::select_provider::<|app|::Source, |app|::LinuxSource>(builder, linux_x86_64);
}
"#;

/// `WindowsSource` returns `windows_body`; the twins differ only there.
fn cycle_main(windows_body: &str) -> String {
    format!(
        "boundary trait Source {{
    machine source(input: u64) -> u64 reaches none ensures result == 7;
}}
WindowsSource satisfies Source {{
    machine source(input: u64) -> u64 reaches none ensures result == 7 {{ {windows_body} }}
}}
LinuxSource satisfies Source {{
    machine source(input: u64) -> u64 reaches none ensures result == 7 {{ 7 }}
}}
machine forwarded(input: u64) -> u64 ensures result == 7 {{ Source::source(input) }}
machine main() crashes? Trap {{
    let value: u64 = forwarded(3);
    transition value == 7 {{ true -> done(), _ -> bad() }}
    machine done() {{}}
    machine bad() crashes Trap {{ crash Trap; }}
}}
"
    )
}

#[test]
fn a_provider_cycle_in_another_row_is_refused() {
    let main_source = cycle_main("forwarded(input)");
    for target in ["linux_x86_64", "windows_x86_64"] {
        let (success, text) = check(target, CYCLE_BUILD, &main_source);
        assert!(
            !success,
            "{target}: the Windows row selects a cycle\n{text}"
        );
        assert!(
            text.contains("selected providers realize a cyclic synchronous `invokes` graph"),
            "{target}: {text}"
        );
    }
    let (_, text) = check("linux_x86_64", CYCLE_BUILD, &main_source);
    assert!(text.contains("the `windows_x86_64` Build row:"), "{text}");
}

#[test]
fn rows_whose_providers_return_check() {
    let (success, text) = check("linux_x86_64", CYCLE_BUILD, &cycle_main("7"));
    assert!(success, "{text}");
}

#[test]
fn an_unfilled_inactive_requirement_still_checks_the_providers_that_row_selects() {
    let build = CYCLE_BUILD.replace(
        "    Build::bind(builder, windows_x86_64",
        "    Build::select_provider::<|app|::Other, |app|::SelectedOther>(builder, linux_x86_64);\n    Build::bind(builder, windows_x86_64",
    );
    let make_main_source = |body: &str| {
        let mut main_source = String::from(
            "boundary trait Other { machine value() -> u64 reaches none ensures result == 0; }\nSelectedOther satisfies Other { machine value() -> u64 reaches none ensures result == 0 { 0 } }\n",
        );
        main_source.push_str(&cycle_main(body).replace(
            "transition value == 7",
            "let other: u64 = Other::value();\n    transition value == 7 && other == 0",
        ));
        main_source
    };
    let (success, text) = check("linux_x86_64", &build, &make_main_source("7"));
    assert!(success, "{text}");
    let (success, text) = check("windows_x86_64", &build, &make_main_source("7"));
    assert!(!success, "{text}");
    assert!(
        text.contains(
            "boundary requirement `Other::value` has no provider on target `windows_x86_64`"
        ),
        "{text}"
    );
    for (scale, expected_success) in [(1, true), (2, false)] {
        let body = format!(
            "let size: u64 = size_of::<Pair>(); let align: u64 = align_of::<Pair>(); let difference: u64 = size - (align * {scale}u64); 7"
        );
        let source = format!("data Pair {{ lo: u64; }}\n{}", make_main_source(&body));
        let (success, text) = check("linux_x86_64", &build, &source);
        assert_eq!(success, expected_success, "{text}");
        if !success {
            assert!(text.contains("the `windows_x86_64` Build row:"), "{text}");
            assert!(text.contains("bounds [-8, -8] lie outside"), "{text}");
        }
    }
    let (success, text) = check(
        "linux_x86_64",
        &build,
        &make_main_source("forwarded(input)"),
    );
    assert!(!success, "{text}");
    assert!(text.contains("the `windows_x86_64` Build row:"), "{text}");
    assert!(
        text.contains("selected providers realize a cyclic synchronous `invokes` graph"),
        "{text}"
    );
}
