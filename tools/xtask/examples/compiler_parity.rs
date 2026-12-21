/*
Linux x86-64 differential parity harness comparing the Rust reference `omega`
CLI against the Omega-hosted compiler (`mbx run -p xtask --example compiler_parity -- ...`).

Four modes are supported:
- Default (`<rust-cli> <hosted-cli>`): compares source diagnostics,
  precondition/postcondition proof rejections (matching exact obligation site,
  not merely a generic nonzero exit), declaration checks, Build activation and
  successor refusals, closed package graphs, bound `Application` runs,
  target-selected providers in source and saved Psi, and
  Psi vs. native execution on trap/return call chains.
- `--interchange <rust-cli> <hosted-cli>`: verifies `psi inspect` fingerprint
  and artifact-byte parity, then publishes call chains, target-selected
  providers and nested package applications as `.psi` artifacts from each
  compiler and runs/compiles them through both compilers using only the
  artifact and its `--trusted-artifact` manifest ID.
- `--supplied [--explicit-alias] <rust-cli> <hosted-cli>`: tests bundled
  package handoff across one- and two-hop `InterpretedBuild` successors
  and direct `Application` imports with native and Psi execution.
- `--self-host <stage-1-cli> <new-directory>`: builds Stage 2 from Stage 1 and
  Stage 3 from Stage 2, runs trap/return probes on each, and asserts Stage 2
  and Stage 3 executables are byte-identical.
*/
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn main() {
    use std::env;
    use std::fs;
    use std::os::unix::process::ExitStatusExt;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Output};

    struct Scratch(PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn run(dir: &Path, exe: &Path, args: &[&str]) -> Output {
        run_with_library(dir, exe, args, None)
    }

    fn run_with_library(dir: &Path, exe: &Path, args: &[&str], library: Option<&Path>) -> Output {
        let mut command = Command::new("timeout");
        if let Some(root) = library {
            command.env("OMEGA_LIBRARY_ROOT", root);
        }
        command
            // A cold hosted Build may spend over 30 seconds loading the toolchain on shared workers.
            .arg("180")
            .arg(exe)
            .args(args)
            .current_dir(dir)
            .output()
            .expect("run compiler or emitted image")
    }

    fn message(out: &Output) -> String {
        format!(
            "{}{}",
            String::from_utf8_lossy(&out.stderr),
            String::from_utf8_lossy(&out.stdout)
        )
    }

    fn proof_location(diagnostic: &str) -> Option<(usize, usize)> {
        let (_, location) = diagnostic.split_once("proof.omg:")?;
        let (line, column) = location.lines().next()?.trim().split_once(':')?;
        Some((line.parse().ok()?, column.parse().ok()?))
    }

    fn proof_exit(diagnostic: &str) -> Option<(usize, usize, usize)> {
        let (_, rest) = diagnostic
            .split_once("cannot prove ensures contract for exit from check_bound at statement ")?;
        let statement = rest.split([':', '\n']).next()?.parse().ok()?;
        let (line, column) = proof_location(rest)?;
        Some((statement, line, column))
    }

    // Compare the first rejected call. Rust also explains the missing fact
    // and can report more failures after the first one.
    fn preconditions(dir: &Path, compilers: &[PathBuf]) -> usize {
        let mut total = 0;
        let mut failures = 0;
        let mut check = |source: String, expected: Option<(&str, usize, usize)>| {
            fs::write(dir.join("proof.omg"), &source).unwrap();
            total += 1;
            for cli in compilers {
                let output = run(dir, cli, &["--check", "proof.omg"]);
                let diagnostic = message(&output);
                let ok = match expected {
                    None => output.status.success(),
                    Some((names, line, column)) => {
                        let refusal =
                            diagnostic.split_once("cannot prove requires contract for call ");
                        output.status.code() == Some(1)
                            && refusal.is_some_and(|(_, rest)| {
                                rest.split([':', '\n']).next() == Some(names)
                                    && proof_location(rest) == Some((line, column))
                            })
                    }
                };
                if !ok {
                    failures += 1;
                    eprintln!(
                        "{cli:?} expected {expected:?}, got {} {diagnostic}\n{source}",
                        output.status
                    );
                }
            }
        };
        for (body, site) in [
            ("_ = guard(7);", None),
            ("_ = guard(8);", Some(("guard from main", 3, 9))),
            (
                "let x: u64 = 8;\n    _ = guard(x);",
                Some(("guard from main", 4, 9)),
            ),
            ("let x: u64 = guard(9);", Some(("guard from main", 3, 18))),
            (
                "let x: u64 = guard(guard(9));",
                Some(("guard from main", 3, 24)),
            ),
        ] {
            check(
                format!(
                    "machine guard(n: u64) -> u64 requires n < 8 {{ n }}\nmachine main() {{\n    {body}\n}}"
                ),
                site,
            );
        }
        for (arguments, site) in [
            ("a, a", None),
            ("a, b", Some(("pair from trial", 3, 5))),
            ("3, 3", None),
            ("3, 2", Some(("pair from trial", 3, 5))),
        ] {
            check(
                format!(
                    "machine pair(x: u64, y: u64) requires x == y {{}}\n\
                machine trial(a: u64, b: u64) requires a < 4 requires b < 4 {{\n    pair({arguments});\n}}\n\
                machine main() {{ trial(2, 3); }}"
                ),
                site,
            );
        }
        println!("{total} precondition checks per compiler, {failures} failures");
        failures
    }

    fn compare_rejection(
        dir: &Path,
        compilers: &[PathBuf],
        args: &[&str],
        status: i32,
        reason: &str,
    ) -> usize {
        let reference = run(dir, &compilers[0], args);
        let hosted = run(dir, &compilers[1], args);
        // An unexpected Rust result is itself a failure, even if both
        // compilers agree. Finish the other independent comparisons.
        if reference.status.code() == Some(status)
            && message(&reference).contains(reason)
            && hosted == reference
        {
            return 0;
        }
        eprintln!(
            "{dir:?} {args:?} expected exit {status} with {reason:?}\nRust {reference:?}\nhosted {hosted:?}"
        );
        1
    }

    // Successful checks can report different file counts and warnings.
    fn compare_acceptance(dir: &Path, compilers: &[PathBuf], entry: &str) -> usize {
        let mut failed = false;
        for cli in compilers {
            let output = run(dir, cli, &["--check", entry]);
            if !output.status.success() {
                eprintln!("{dir:?} {cli:?} expected --check {entry} to succeed, got {output:?}");
                failed = true;
            }
        }
        usize::from(failed)
    }

    fn declaration_checks(dir: &Path, compilers: &[PathBuf]) -> usize {
        let cases = [
            (
                "result-domain",
                "data Token { id: u64; } domain Token::Granted;
boundary trait Issue { machine grant(root: Token) -> Token reaches none
    ensures result in Token::Granted; }",
            ),
            (
                "mixed-result",
                "data Token { id: u64; } domain Token::Granted;
boundary trait Issue { machine grant(root: Token) -> Token reaches none
    ensures result in Token::Granted, result.id == root.id; }",
            ),
            (
                "installed-layout",
                "use {omega}/language/core/memory/c_layout.omg;
public data Probe { x: u64; } public data View = |c_layout|::CLayout<Probe>;",
            ),
            (
                "installed-reflection",
                "use {omega}/language/core/types/reflect.omg;
public data View = |reflect|::FieldInfo;",
            ),
        ];
        let mut failures = 0;
        for (name, source) in cases {
            let case = dir.join(name);
            fs::create_dir(&case).unwrap();
            fs::write(case.join("main.omg"), source).unwrap();
            failures += compare_acceptance(&case, compilers, "main.omg");
        }
        println!(
            "{}/{} declaration checks passed",
            cases.len() - failures,
            cases.len()
        );
        failures
    }

    fn run_inputs(dir: &Path, compilers: &[PathBuf]) -> usize {
        write_chain(dir, 4, false);
        let mut failures = 0;
        for (args, status, reason) in [
            (
                &["run", "chain.omg", "--build-input"][..],
                64,
                "--build-input requires a normalized relative path",
            ),
            (
                &["run", "--optional-build-input", "--tests", "chain.omg"],
                64,
                "--optional-build-input requires a normalized relative path",
            ),
            (
                &["run", "--build-input", "../outside", "chain.omg"],
                64,
                "source capture entry must be a normalized relative path",
            ),
            (
                &[
                    "run",
                    "--build-input",
                    "chain.omg",
                    "--optional-build-input",
                    "chain.omg",
                    "chain.omg",
                ],
                64,
                "duplicate source entry",
            ),
            (
                &["run", "--optional-build-input", "chain.omg", "program.psi"],
                64,
                "Build source inputs require a source Build",
            ),
            (
                &["run", "--optional-build-input", "absent", "chain.omg"],
                200,
                "required compilation source is absent",
            ),
            (
                &[
                    "run",
                    "--build-input",
                    "chain.omg",
                    "--build-input",
                    "absent",
                    "chain.omg",
                ],
                200,
                "required source capture entry",
            ),
        ] {
            failures += compare_rejection(dir, compilers, args, status, reason);
        }
        failures
    }

    // The provider satisfies its base. Only selection through the refined
    // argument forbids the declared operation.
    fn rejected_refinement(axis: &str) -> String {
        format!(
            "trait Logger {{ machine flush() reaches none {axis}?; }}\n\
             trait LocalLogger = Logger {{ machine * {axis} false; }}\n\
             Selected satisfies Logger {{ machine flush() reaches none {axis}? {{}} }}\n\
             trait RequiresLocal<const Log: LocalLogger> {{}}\n\
             ApplicationLog satisfies RequiresLocal<Selected> {{}}"
        )
    }

    fn source_diagnostics(dir: &Path, compilers: &[PathBuf]) -> usize {
        let mut total = 0;
        let mut failures = 0;
        let mut check = |source: &str, reason: &str| {
            fs::write(dir.join("main.omg"), source).unwrap();
            for op in ["--check", "build"] {
                total += 1;
                failures += compare_rejection(dir, compilers, &[op, "main.omg"], 1, reason);
            }
        };
        for (declaration, reason) in [
            (
                "public boundary trait Reader { machine take(value: @Missing) reaches none; }",
                "`Missing` while reading the trait of `Reader`",
            ),
            (
                "public trait Reader { machine take() -> Missing; }",
                "`Missing` while reading the trait of `Reader`",
            ),
            (
                "machine read() -> u64 { 1 } machine ignore() { read(); }",
                "use the returned value or explicitly discard it with `_ =`",
            ),
            (&rejected_refinement("blocks"), "machine `flush` (blocking)"),
            (
                &rejected_refinement("suspends"),
                "machine `flush` (suspension)",
            ),
            ("public data Item = Missing;", "`Missing`"),
            ("public data Item = [Missing; 2];", "`Missing`"),
            (
                "public data Item = Missing; public data Next = Item;",
                "`Missing`",
            ),
            (
                "public data Item { value: Missing; }",
                "`Missing` while reading the data declaration of `Item`",
            ),
            (
                "machine read(value: Missing) {}",
                "`Missing` while reading the signature of `read`",
            ),
            (
                "machine read() -> Missing {}",
                "`Missing` while reading the signature of `read`",
            ),
            (
                "data Rate { n: i64; } machine read() { let rate: Rate = Rate { n: true }; }",
                "scalar carrier `bool8` but the field it initializes requires `i64`",
            ),
            (
                "data Item { value: i32; } machine read(item: @mutable Item) { item.value = true; }",
                "scalar carrier `bool8` but the place it is assigned to requires `i32`",
            ),
            (
                "machine read() { let ok: bool8 = true; let x: u64 = ok; }",
                "scalar carrier `bool8` but the local it initializes requires `u64`",
            ),
            (
                "machine take(x: u8) {} machine read() { take(true); }",
                "scalar carrier `bool8` but the parameter it is passed for requires `u8`",
            ),
            (
                "machine read() -> i32 { true }",
                "scalar carrier `bool8` but the machine's result requires `i32`",
            ),
            (
                "machine read() { let xs: [u32; 1] = [true]; }",
                "scalar carrier `bool8` but the array element it initializes requires `u32`",
            ),
            (
                "machine read() { let x: bool8 = 2u64; }",
                "this literal has scalar carrier `u64` but its context requires `bool8`",
            ),
            (
                "machine read() { let x: u16 = 2u8; }",
                "this literal has scalar carrier `u8` but its context requires `u16`",
            ),
            (
                "machine read() -> i64 { 2u64 }",
                "this literal has scalar carrier `u64` but its context requires `i64`",
            ),
            (
                "machine take(xs: @[i64; 2]) {} machine read() { take(@[1, 2u64]); }",
                "this literal has scalar carrier `u64` but its context requires `i64`",
            ),
            (
                "machine read() { let xs: [i64; 2] = [1i64, 2u64]; }",
                "this literal has scalar carrier `u64` but its context requires `i64`",
            ),
            (
                "domain u64::Small; machine read() { let x: u64 in Small = 4u64; }",
                "carries no domain and the local it initializes declares `u64::Small`",
            ),
            (
                "domain u64::Small; domain u64::Other; machine read() { let x: u64 in Small = 4u64 as +Other; }",
                "carries `u64::Other` and the local it initializes declares `u64::Small`",
            ),
            (
                "domain u64::Small; machine read() { let x: u64 in Small = 4u64 as +Small; let y: u64 = x; }",
                "carries `u64::Small` and the local it initializes declares no domain",
            ),
            (
                "domain u64::Small; machine read() { mutable x: u64 in Small; x = 4u64; }",
                "carries no domain and the place it is assigned to declares `u64::Small`",
            ),
            (
                "machine read() { let xs: [u8; 2] = []; }",
                "supplied array has 0 while reading the local binding of `read::entry::xs`",
            ),
            (
                "machine read() -> [u8; 2] { [0, 1, 2] }",
                "supplied array has 3 while reading the body of `read`",
            ),
            (
                "machine get(a: [u32; 3]) -> u32 { let n: u32 = a[3]; n }",
                "local `n`: cannot prove index `3` is within length 3",
            ),
            (
                "machine get(a: [u32; 3]) -> u32 { a[5] }",
                "return value: cannot prove index `5` is within length 3",
            ),
            (
                "machine put(a: @mutable [u32; 4]) { a[4] = 0; }",
                "state `entry`: cannot prove index `4` is within length 4",
            ),
            (
                "machine sum(a: u32, b: u32) -> u32 { let first: u32 = a; let x: u32 = first + b; x }",
                "state `entry` local `x` may overflow `u32`",
            ),
            (
                "machine gap(a: u64, b: u64) -> u64 { a - b }",
                "state `entry` return value may overflow `u64`",
            ),
            (
                "machine scale(a: u32, b: u32) -> u32 { let area: u32 = a * b; area }",
                "state `entry` local `area` may overflow `u32`",
            ),
        ] {
            check(
                &format!("// source check\n{declaration}\nmachine main() {{}}\n"),
                reason,
            );
        }
        // The refusal belongs to the imported file. The entry has no third line.
        fs::write(
            dir.join("extra.omg"),
            "// imported declaration\n\npublic machine read() -> Missing { 1 }\n",
        )
        .unwrap();
        check(
            "use extra.omg as extra;\nmachine main() -> i32 { |extra|::read() }\n",
            "extra.omg:3:26",
        );
        fs::remove_file(dir.join("extra.omg")).unwrap();
        // The bound entry can fail during formation, before its body is read.
        for source in [
            "machine main(x: Missing) {}",
            "machine main() -> Missing { 0 }",
        ] {
            check(source, "`Missing` while reading the signature of `main`");
        }
        check(
            "public data Item = [Missing; 4];\nmachine main(x: Item) {}",
            "`Missing`",
        );
        println!(
            "{}/{total} source diagnostics matched status, stdout and stderr",
            total - failures
        );
        failures
    }

    fn predecessor_settings(dir: &Path, compilers: &[PathBuf]) -> usize {
        fs::write(dir.join("entry.omg"), "public machine selected() {}").unwrap();
        fs::write(
            dir.join("next.omg"),
            r#"machine build(b: @mutable BuildPlan) { b.product = BuildProduct::Package { name: "terminal" }; }"#,
        )
        .unwrap();
        let mut failures = 0;
        let mut total = 0;
        for (imports, selection) in [
            (
                "use entry.omg as app;",
                "Build::bind(builder, linux_x86_64::ProgramEntry, |app|::selected);",
            ),
            ("", "builder.tests.disabled = true;"),
            ("", "builder.proof.index_expansion_terms = 63;"),
        ] {
            fs::write(
                dir.join("build.omg"),
                format!(
                    r#"{imports}
machine build(builder: @mutable BuildPlan) {{
    {selection}
    builder.product = BuildProduct::InterpretedBuild {{ entry: "next.omg" }};
}}"#
                ),
            )
            .unwrap();
            for (mode, code) in [("build", 1), ("--check", 1), ("run", 200)] {
                total += 1;
                failures += compare_rejection(
                    dir,
                    compilers,
                    &[mode, "build.omg"],
                    code,
                    "this interpreted successor has an unsupported executable selection or setting",
                );
            }
        }
        println!("{}/{total} predecessor refusals matched", total - failures);
        failures
    }

    fn check_entry_diagnostics(dir: &Path, compilers: &[PathBuf]) -> usize {
        // Deliberately make both sources invalid for different reasons.
        // The requested file must still be admitted before choosing Build.
        fs::write(
            dir.join("build.omg"),
            "machine build(builder: @mutable BuildPlan) {}\n",
        )
        .unwrap();
        let source = "machine read(value: Missing) {}\nmachine main() {}\n";
        fs::write(dir.join("main.omg"), source).unwrap();
        fs::write(dir.join("other.omg"), source).unwrap();
        let build = "Build activation failed: Build returned no project role";
        let direct = "`Missing` while reading the signature of `read`";
        let cases: &[(&[&str], &str)] = &[
            (&["--check", "main.omg"], build),
            (
                &[
                    "--check",
                    "--build-input",
                    "main.omg",
                    "--build-input",
                    "build.omg",
                    "main.omg",
                ],
                build,
            ),
            (
                &[
                    "--check",
                    "--build-input",
                    "main.omg",
                    "--optional-build-input",
                    "build.omg",
                    "main.omg",
                ],
                build,
            ),
            (
                &["--check", "--build-input", "main.omg", "main.omg"],
                direct,
            ),
            (&["--check", "other.omg"], direct),
            (&["build", "main.omg"], direct),
        ];
        let failures = cases
            .iter()
            .map(|(args, reason)| compare_rejection(dir, compilers, args, 1, reason))
            .sum::<usize>();
        println!(
            "{}/{} check entry diagnostics matched status, stdout and stderr",
            cases.len() - failures,
            cases.len()
        );
        failures
    }

    // The hosted and Alpha compiler entries share a name but live in
    // different modules. Neither binding order nor the name picks the body.
    fn entry_modules(dir: &Path, compilers: &[PathBuf]) -> usize {
        let mut failures = 0;
        for (index, cli) in compilers.iter().enumerate() {
            for wrong in [false, true] {
                let case = dir.join(format!("entries-{index}-{wrong}"));
                fs::create_dir(&case).unwrap();
                let primary = "Build::bind(builder, linux_x86_64::ProgramEntry, |app|::start);";
                let other = "Build::bind(builder, alpha_bootstrap::ProgramEntry, |alt|::start);";
                let (first, second) = if wrong {
                    (primary, other)
                } else {
                    (other, primary)
                };
                fs::write(
                    case.join("build.omg"),
                    format!(
                        r#"use main.omg as app;
use alternate.omg as alt;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "entries" }};
    {first}
    {second}
}}"#
                    ),
                )
                .unwrap();
                for (file, trap) in [("main.omg", wrong), ("alternate.omg", !wrong)] {
                    let body = if trap {
                        "public machine start() crashes? Trap { crash Trap; }"
                    } else {
                        "public machine start() {}"
                    };
                    fs::write(case.join(file), body).unwrap();
                }
                failures += calls(&case, cli, "build.omg", wrong);
                failures += interchange(&case, "build.omg", cli, compilers, wrong);
                fs::write(case.join("alternate.omg"), "machine other() {}").unwrap();
                let refused = run(
                    &case,
                    cli,
                    &["--check", "--target", "linux_x86_64", "build.omg"],
                );
                if refused.status.code() != Some(1) || !message(&refused).contains("|alt|::start") {
                    eprintln!("{cli:?} lost the unselected entry diagnostic: {refused:?}");
                    failures += 1;
                }
            }
        }
        failures
    }

    fn check_products(dir: &Path, compilers: &[PathBuf]) -> usize {
        let mut failures = 0;
        let mut total = 0;
        for kind in ["Package", "Application"] {
            fs::write(
                dir.join("build.omg"),
                format!(
                    r#"machine build(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::{kind} {{ name: "example" }}; }}"#
                ),
            )
            .unwrap();
            for entry in ["main.omg", "build.omg"] {
                let args = ["--check", entry];
                for source in [
                    "machine counter(a: u32, b: u32) -> u32 { a - b }\n",
                    "public data Item = Missing;\nmachine main() {}\n",
                    &format!("{}\nmachine main() {{}}\n", rejected_refinement("blocks")),
                    &format!("{}\nmachine main() {{}}\n", rejected_refinement("suspends")),
                ] {
                    fs::write(dir.join("main.omg"), source).unwrap();
                    total += 1;
                    failures += compare_rejection(dir, compilers, &args, 1, "in package `example`");
                }
                fs::write(dir.join("main.omg"), "machine main() {}\n").unwrap();
                total += 1;
                if kind == "Application" {
                    failures += compare_rejection(
                        dir,
                        compilers,
                        &args,
                        1,
                        "has no unique checked entry contract",
                    );
                } else {
                    failures += compare_acceptance(dir, compilers, entry);
                }
            }
        }
        println!(
            "{}/{total} selected product checks matched (exact rejections, success status)",
            total - failures
        );
        failures
    }

    fn build_source(kind: &str, name: &str, dependencies: &[&str], entry: Option<&str>) -> String {
        let mut source = String::new();
        if !dependencies.is_empty() {
            source.push_str("use {omega}/build/dependency.omg;\n");
        }
        if entry.is_some() {
            source.push_str("use entry.omg as app;\n");
        }
        source.push_str(&format!(
            "machine build(builder: @mutable BuildPlan) {{\n    builder.product = BuildProduct::{kind} {{ name: \"{name}\" }};\n"
        ));
        for dependency in dependencies {
            source.push_str(&format!(
                "    _ = Build::dependency(builder, |dependency|::from_source(Source::Path {{ location: \"../{dependency}\" }}));\n"
            ));
        }
        if let Some(name) = entry {
            source.push_str(&format!(
                "    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::{name});\n"
            ));
        }
        source.push_str("}\n");
        source
    }

    // Stage 2 reaches the same installed library through several packages.
    // Replaying its provider and native selections used to fail on edge four.
    fn shared_bundle(dir: &Path, compilers: &[PathBuf]) -> usize {
        let dependencies = ["first", "second", "third", "fourth"];
        for name in dependencies {
            let package = dir.join(name);
            fs::create_dir(&package).unwrap();
            fs::write(
                package.join("build.omg"),
                format!(
                    r#"use {{omega}}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Package {{ name: "{name}" }};
    _ = Build::dependency(builder, |dependency|::from_source(Source::Bundled {{ name: "system" }}));
}}"#
                ),
            )
            .unwrap();
        }
        let mut failures = 0;
        for (index, cli) in compilers.iter().enumerate() {
            let app = dir.join(format!("client-{index}"));
            fs::create_dir(&app).unwrap();
            write_bound_application(&app, false, &dependencies);
            let out = run(
                &app,
                cli,
                &["--check", "--target", "linux_x86_64", "build.omg"],
            );
            if !out.status.success() {
                eprintln!(
                    "{cli:?} failed to check a shared bundled dependency: {}",
                    message(&out)
                );
                failures += 1;
            }
        }
        failures
    }

    fn closed_packages(dir: &Path, compilers: &[PathBuf]) -> usize {
        let mut failures = 0;
        let mut total = 0;
        for nested in [false, true] {
            let case = dir.join(if nested { "nested" } else { "direct" });
            fs::create_dir(&case).unwrap();
            let package = r#"builder.product = BuildProduct::Package { name: "local_unit" };"#;
            let entry = if nested {
                fs::create_dir(case.join("generated")).unwrap();
                fs::write(
                    case.join("generated/policy.omg"),
                    format!(
                        "public machine configure(builder: @mutable BuildPlan) {{ {package} }}"
                    ),
                )
                .unwrap();
                fs::write(
                    case.join("generated/configure.omg"),
                    "use generated/policy.omg;\nmachine build(builder: @mutable BuildPlan) { |policy|::configure(builder); }",
                )
                .unwrap();
                r#"builder.product = BuildProduct::InterpretedBuild { entry: "generated/configure.omg" };"#
            } else {
                package
            };
            fs::write(
                case.join("build.omg"),
                format!("machine build(builder: @mutable BuildPlan) {{ {entry} }}"),
            )
            .unwrap();
            for op in ["build", "--check"] {
                for (index, cli) in compilers.iter().enumerate() {
                    total += 1;
                    let out = format!("out-{index}-{op}");
                    let result = run(&case, cli, &[op, "--build-dir", &out, "build.omg"]);
                    if !result.status.success()
                        || !result.stderr.is_empty()
                        || case.join(out).join("omega-program").exists()
                    {
                        eprintln!("{case:?} {cli:?} {op} expected no image, got {result:?}");
                        failures += 1;
                    }
                }
            }
            // A successor still selects main.omg in the original package.
            fs::write(case.join("main.omg"), "public machine read(m: Missing) {}").unwrap();
            total += 1;
            failures += compare_rejection(
                &case,
                compilers,
                &["--check", "build.omg"],
                1,
                "in package `local_unit`",
            );
        }
        // Returning after one child or using the wrong issuer can also
        // produce exit 1. Require the diagnostic from the second grandchild.
        let case = dir.join("dependency");
        for (name, dependencies) in [
            ("root", &["leaf", "left"][..]),
            ("left", &["leaf", "wrong"][..]),
            ("leaf", &[][..]),
            ("wrong", &[][..]),
        ] {
            let package = case.join(name);
            fs::create_dir_all(&package).unwrap();
            let kind = if name == "wrong" {
                "Application"
            } else {
                "Package"
            };
            let source = build_source(kind, name, dependencies, None);
            fs::write(package.join("build.omg"), source).unwrap();
            fs::write(
                package.join("main.omg"),
                "public machine value() -> u64 { 1 }",
            )
            .unwrap();
        }
        total += 1;
        failures += compare_rejection(
            &case,
            compilers,
            &["build", "--build-dir", "out", "root/build.omg"],
            1,
            "Build provider dependency must declare a package",
        );
        // An entry which never imports the dependency must still join the
        // grandchild Build. Once fixed, its invalid Product stays unselected.
        let app = case.join("client");
        fs::create_dir(&app).unwrap();
        write_bound_application(&app, false, &["left"]);
        total += 1;
        let mut refusal_failures = compare_rejection(
            &app,
            compilers,
            &["build", "--build-dir", "refused", "build.omg"],
            1,
            "Build provider dependency must declare a package",
        );
        if app.join("refused/omega-program").exists() {
            eprintln!("{app:?} published a native image after a rejected package Build");
            refusal_failures = 1;
        }
        failures += refusal_failures;
        fs::write(
            case.join("wrong/build.omg"),
            build_source("Package", "wrong", &[], None),
        )
        .unwrap();
        fs::write(
            case.join("wrong/main.omg"),
            "public machine untouched(value: Missing) {}",
        )
        .unwrap();
        for (index, cli) in compilers.iter().enumerate() {
            let app = case.join(format!("client-{index}"));
            fs::create_dir(&app).unwrap();
            write_bound_application(&app, false, &["left"]);
            total += 1;
            failures += calls(&app, cli, "build.omg", false);
        }
        for wrong in [false, true] {
            for (index, cli) in compilers.iter().enumerate() {
                let app = case.join(format!("import-{index}-{wrong}"));
                write_nested_application(&case, &app, wrong);
                total += 1;
                failures += calls(&app, cli, "build.omg", wrong);
            }
        }
        // A dependency may register tests. Import its ordinary machine
        // and make accidental execution of the test observable.
        fs::write(
            case.join("leaf/build.omg"),
            r#"use checks.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "leaf" };
    _ = builder.tests.group::<|checks|::Tests::run>();
}"#,
        )
        .unwrap();
        fs::write(
            case.join("leaf/checks.omg"),
            "public trait Tests { machine run() crashes? Trap; }
public machine test_trap() satisfies Tests::run crashes? Trap { crash Trap; }",
        )
        .unwrap();
        for (index, cli) in compilers.iter().enumerate() {
            let app = case.join(format!("registered-{index}"));
            write_nested_application(&case, &app, false);
            total += 1;
            failures += calls(&app, cli, "build.omg", false);
        }
        // A ceiling on the direct edge does not require its imported
        // implementation to spend that authority.
        for (index, cli) in compilers.iter().enumerate() {
            let app = case.join(format!("ceiling-{index}"));
            write_nested_application(&case, &app, false);
            fs::write(
                app.join("build.omg"),
                r#"use entry.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg as proc_exit;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "probe" };
    let services: [BoundaryServiceReference; 1] = [
        Build::service::<|proc_exit|::ProcessExit>(builder)
    ];
    let left: DependencyDescription = |dependency|::from_source(Source::Path { location: "../left" });
    _ = |dependency|::add(builder, left, @services[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::start);
}"#,
            )
            .unwrap();
            total += 1;
            failures += calls(&app, cli, "build.omg", false);
        }
        // This time only the child declares a ceiling. Its Build VM
        // has already returned when the Application is checked.
        fs::write(
            case.join("left/build.omg"),
            r#"use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg as proc_exit;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "left" };
    let services: [BoundaryServiceReference; 1] = [
        Build::service::<|proc_exit|::ProcessExit>(builder)
    ];
    let leaf: DependencyDescription = |dependency|::from_source(Source::Path { location: "../leaf" });
    _ = |dependency|::add(builder, leaf, @services[..]);
}"#,
        )
        .unwrap();
        for (index, cli) in compilers.iter().enumerate() {
            let app = case.join(format!("child-ceiling-{index}"));
            write_nested_application(&case, &app, false);
            total += 1;
            failures += calls(&app, cli, "build.omg", false);
        }
        // Only the selected export determines this use's reach. An
        // unrelated service on the very same edge grants nothing.
        let case = dir.join("dependency-reach");
        fs::create_dir_all(case.join("leaf")).unwrap();
        fs::write(
            case.join("leaf/build.omg"),
            r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "leaf" };
}"#,
        )
        .unwrap();
        fs::write(
            case.join("leaf/main.omg"),
            r#"use {omega}/language/core/process/process_exit.omg;
public machine live() -> u64 reaches |process_exit|::ProcessExit { 1u64 }
public machine pure() -> u64 { 1u64 }
"#,
        )
        .unwrap();
        for (name, ceiling, live, allowed) in [
            (
                "allowed",
                Some(("process/process_exit", "ProcessExit")),
                true,
                true,
            ),
            ("missing", None, true, false),
            (
                "other",
                Some(("authority/process_authority", "StandardOutput")),
                true,
                false,
            ),
            ("unused", None, false, true),
        ] {
            let (service_import, registration) = match ceiling {
                Some((path, service)) => (
                    format!("use {{omega}}/language/core/{path}.omg as api;"),
                    format!(
                        r#"let services: [BoundaryServiceReference; 1] = [Build::service::<|api|::{service}>(builder)];
    _ = |dependency|::add(builder, leaf, @services[..]);"#
                    ),
                ),
                None => (
                    String::new(),
                    "_ = Build::dependency(builder, leaf);".into(),
                ),
            };
            let build = format!(
                r#"use entry.omg as app;
use {{omega}}/build/dependency.omg;
{service_import}
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "probe" }};
    let leaf: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "../leaf" }});
    {registration}
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::start);
}}"#
            );
            let (import, reach, callee) = if live {
                (
                    "use {omega}/language/core/process/process_exit.omg;",
                    " reaches |process_exit|::ProcessExit",
                    "live",
                )
            } else {
                ("", "", "pure")
            };
            let entry = format!(
                r#"use {{leaf}}/main.omg;
{import}
public machine start(){reach} crashes? Trap {{
    transition |main|::{callee}() == 1u64 {{
        true -> {{}},
        false -> {{ crash Trap; }}
    }}
}}"#
            );
            for (index, cli) in compilers.iter().enumerate() {
                let app = case.join(format!("{name}-{index}"));
                fs::create_dir(&app).unwrap();
                fs::write(app.join("build.omg"), &build).unwrap();
                fs::write(app.join("entry.omg"), &entry).unwrap();
                total += 1;
                let result = run(
                    &app,
                    cli,
                    &["--check", "--target", "linux_x86_64", "build.omg"],
                );
                let matched = if allowed {
                    result.status.success()
                } else {
                    result.status.code() == Some(1)
                        && message(&result).contains("dependency `leaf` exceeds its reach ceiling with service `ProcessExit`")
                };
                if !matched {
                    eprintln!("{cli:?} dependency reach {name} got {result:?}");
                    failures += 1;
                }
            }
        }
        println!("{}/{total} closed package checks passed", total - failures);
        failures
    }

    fn supplied_packages(dir: &Path, compilers: &[PathBuf], explicit_alias: bool) -> usize {
        // Registry names and import names differ from the directory names.
        let library = dir.join("library");
        fs::create_dir(&library).unwrap();
        let installed = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
        assert!(
            Command::new("cp")
                .arg("-R")
                .arg(installed.join("core"))
                .arg(installed.join("build"))
                .arg(&library)
                .status()
                .unwrap()
                .success()
        );
        fs::write(
            library.join("packages.tsv"),
            "alpha\tfirst_dir\nbeta\tsecond_dir\ngamma\tthird_dir\n",
        )
        .unwrap();
        for (name, folder, answer) in [
            ("alpha", "first_dir", 41),
            ("beta", "second_dir", 2),
            ("gamma", "third_dir", 13),
        ] {
            let root = library.join(folder);
            fs::create_dir(&root).unwrap();
            fs::write(
                root.join("build.omg"),
                format!(r#"machine build(b: @mutable BuildPlan) {{ b.product = BuildProduct::Package {{ name: "{name}" }}; }}"#),
            )
            .unwrap();
            fs::write(
                root.join("value.omg"),
                format!("public machine answer() -> u64 {{ {answer} }}"),
            )
            .unwrap();
        }

        let project = dir.join("consumer");
        fs::create_dir(&project).unwrap();
        // Test the successor independently of the predecessor's ability to
        // publish a mutable DependencyDescription. Both paths use both inputs.
        let (first, registration) = if explicit_alias {
            (
                "math",
                r#"mutable desc: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "alpha" });
    |dependency|::with_alias(@mutable desc, "math");
    _ = |dependency|::add(builder, desc);"#,
            )
        } else {
            (
                "alpha",
                r#"_ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "alpha" }));"#,
            )
        };
        fs::write(
            project.join("build.omg"),
            format!(
                r#"use {{omega}}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {{
    {registration}
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled {{ name: "beta" }}));
    builder.product = BuildProduct::InterpretedBuild {{ entry: "next.omg" }};
}}"#
            ),
        )
        .unwrap();
        let mut failures = 0;
        // Only the middle Build registers gamma. Its successor cannot
        // reach either outcome by reusing the original receiver or pages.
        for (hops, expected) in [(1, 41), (1, 2), (2, 13), (2, 12)] {
            let (imports, action, first_answer) = if hops == 2 {
                fs::write(
                    project.join("final.omg"),
                    format!(
                        r#"use {{gamma}}/value.omg;
machine build(builder: @mutable BuildPlan) {{
    transition |value|::answer() == {expected} && builder.arguments.length == 0 {{
        true -> {{ builder.product = BuildProduct::Package {{ name: "verified" }}; }},
        false -> {{}}
    }}
}}"#
                    ),
                )
                .unwrap();
                (
                    "use {omega}/build/dependency.omg;",
                    r#"_ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "gamma" }));
            builder.product = BuildProduct::InterpretedBuild { entry: "final.omg" };"#,
                    41,
                )
            } else {
                (
                    "",
                    r#"builder.product = BuildProduct::Package { name: "verified" };"#,
                    expected,
                )
            };
            fs::write(
                project.join("next.omg"),
                format!(
                    r#"use {{{first}}}/value.omg as selected;
use {{beta}}/value.omg as other;
{imports}
machine build(builder: @mutable BuildPlan) {{
    let first: u64 = |selected|::answer();
    let second: u64 = |other|::answer();
    transition first == {first_answer} && second == 2 && builder.arguments.length == 0 {{
        true -> {{ {action} }},
        false -> {{}}
    }}
}}"#
                ),
            )
            .unwrap();
            for (index, cli) in compilers.iter().enumerate() {
                let out = format!("out-{index}-{expected}");
                let result = Command::new("timeout")
                    .arg("180")
                    .arg(cli)
                    .args([
                        "build",
                        "--target",
                        "linux_x86_64",
                        "--build-dir",
                        &out,
                        "build.omg",
                        "--build-args",
                        "parent",
                    ])
                    .current_dir(&project)
                    .env("OMEGA_LIBRARY_ROOT", &library)
                    .output()
                    .unwrap();
                let valid = if matches!(expected, 41 | 13) {
                    result.status.success() && result.stderr.is_empty()
                } else {
                    result.status.code() == Some(1)
                        && message(&result).contains("Build returned no project role")
                };
                if !valid || project.join(out).join("omega-program").exists() {
                    eprintln!(
                        "{cli:?} supplied package, hops={hops}, expected={expected}: {result:?}"
                    );
                    failures += 1;
                }
            }
        }
        // The Application has its own registrations. Both packages define
        // value.omg::answer. A stale batch or a lookup by alias changes the result.
        let app = dir.join("application");
        fs::create_dir(&app).unwrap();
        fs::write(
            app.join("build.omg"),
            format!(
                r#"use {{omega}}/build/dependency.omg;
use entry.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "probe" }};
    {registration}
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled {{ name: "beta" }}));
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::start);
}}"#
            ),
        )
        .unwrap();
        for wrong in [false, true] {
            let expected = if wrong { 2 } else { 41 };
            fs::write(
                app.join("entry.omg"),
                format!(
                    r#"use {{{first}}}/value.omg as selected;
use {{beta}}/value.omg as other;
public machine start() crashes? Trap {{
    transition |selected|::answer() == {expected}u64 && |other|::answer() == 2u64 {{
        true -> {{}},
        false -> {{ crash Trap; }}
    }}
}}"#
                ),
            )
            .unwrap();
            for cli in compilers {
                failures += calls_with_library(&app, cli, "build.omg", wrong, Some(&library));
            }
        }
        failures
    }

    fn activation_diagnostics(dir: &Path, compilers: &[PathBuf]) -> usize {
        let mut total = 0;
        let mut failures = 0;
        for (body, reason) in [
            ("", "Build returned no project role"),
            (
                r#"builder.product = BuildProduct::Package { name: "" };"#,
                "package identity ``",
            ),
            (
                r#"builder.product = BuildProduct::Application { name: "hello world" };"#,
                "package identity `hello world`",
            ),
            (
                r#"builder.proof.index_expansion_terms = 0; builder.product = BuildProduct::Package { name: "fixture" };"#,
                "Build.proof.index_expansion_terms must be a positive integer",
            ),
            (
                r#"builder.product = BuildProduct::InterpretedBuild { entry: "" };"#,
                "Build successor entry must be a normalized package-relative",
            ),
        ] {
            fs::write(
                dir.join("build.omg"),
                format!("machine build(builder: @mutable BuildPlan) {{ {body} }}\n"),
            )
            .unwrap();
            for (op, status) in [("--check", 1), ("build", 1), ("run", 200)] {
                total += 1;
                failures += compare_rejection(
                    dir,
                    compilers,
                    &[op, "build.omg"],
                    status,
                    &format!("Build activation failed: {reason}"),
                );
            }
        }
        println!(
            "{}/{total} Build activation diagnostics matched status, stdout and stderr",
            total - failures
        );
        failures
    }

    fn successor_diagnostics(dir: &Path, compilers: &[PathBuf]) -> usize {
        let follow = |entry: &str| {
            format!(
                r#"machine build(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::InterpretedBuild {{ entry: "{entry}" }}; }}"#
            )
        };
        let first = "generated/first.omg";
        let last = "generated/last.omg";
        fs::write(dir.join("build.omg"), follow(first)).unwrap();
        let mut total = 0;
        let mut failures = 0;
        let mut check = |reason: &str| {
            for (op, status) in [("--check", 1), ("build", 1), ("run", 200)] {
                total += 1;
                failures += compare_rejection(dir, compilers, &[op, "build.omg"], status, reason);
            }
        };
        // Distinguish the first absent component from the requested entry.
        check("captured entry is absent: generated");
        fs::create_dir(dir.join("generated")).unwrap();
        fs::write(dir.join(first), follow(last)).unwrap();
        check("captured entry is absent: generated/last.omg");
        fs::write(dir.join(last), follow(first)).unwrap();
        check("Build successor repeats the same inputs for");
        println!(
            "{}/{total} successor diagnostics matched status, stdout and stderr",
            total - failures
        );
        failures
    }

    fn write_chain(dir: &Path, depth: usize, wrong: bool) {
        let mut source = String::new();
        let mut arg = "x".to_owned();
        for step in 0..depth {
            source.push_str(&format!(
                "machine step{step}(x: u64) -> u64 {{ {arg} +% {}u64 }}\n",
                step + 1
            ));
            arg = format!("step{step}(x)");
        }
        let expected = 9 + (1..=depth).sum::<usize>() + usize::from(wrong);
        source.push_str(&format!(
            "machine main() crashes? Trap {{
    transition step{}(9u64) == {expected}u64 {{
        true -> {{}},
        false -> {{ crash Trap; }}
    }}
}}",
            depth - 1
        ));
        fs::write(dir.join("chain.omg"), source).unwrap();
    }

    // A trapped guest still completed the observation. Its crash belongs in
    // termination.tsv, with no diagnostic on the compiler's own stderr.
    fn captured(dir: &Path, cli: &Path, input: &[&str], wrong: bool) -> usize {
        let mut args = vec![
            "run",
            "--target",
            "linux_x86_64",
            "--outputs",
            "observation",
        ];
        args.extend_from_slice(input);
        let output = run(dir, cli, &args);
        let files = dir.join("observation");
        let expected = if wrong {
            "psi\tcrash\tTrap\n"
        } else {
            "psi\treturn\n"
        };
        let termination = fs::read_to_string(files.join("termination.tsv"));
        if output.status.success()
            && output.stdout.is_empty()
            && output.stderr.is_empty()
            && termination.as_deref().ok() == Some(expected)
            && ["stdout", "stderr"]
                .iter()
                .all(|file| fs::read(files.join(file)).is_ok_and(|bytes| bytes.is_empty()))
        {
            return 0;
        }
        eprintln!("{dir:?} {cli:?} {args:?} expected {expected:?}, got {termination:?} {output:?}");
        1
    }

    // Alter only the imported body. Both outcomes must flow through the
    // selected ProgramEntry, including when it is not named main.
    fn write_bound_application(dir: &Path, wrong: bool, dependencies: &[&str]) {
        let build = build_source("Application", "probe", dependencies, Some("start"));
        fs::write(dir.join("build.omg"), build).unwrap();
        fs::write(
            dir.join("entry.omg"),
            "use helper.omg;
public machine start() crashes? Trap {
    transition |helper|::one() == 1u64 {
        true -> {},
        false -> { crash Trap; }
    }
}",
        )
        .unwrap();
        let value = if wrong { 2 } else { 1 };
        fs::write(
            dir.join("helper.omg"),
            format!("public machine one() -> u64 {{ {value}u64 }}"),
        )
        .unwrap();
    }

    // Only left registered leaf. Both own main.omg, and leaf's relative
    // helper.omg must not resolve to the client's file of the same name.
    fn write_nested_application(case: &Path, app: &Path, wrong: bool) {
        fs::create_dir(app).unwrap();
        write_bound_application(app, false, &["left"]);
        fs::write(
            app.join("helper.omg"),
            "use {left}/main.omg;\npublic machine one() -> u64 { |main|::value() }",
        )
        .unwrap();
        fs::write(
            case.join("left/main.omg"),
            "use {leaf}/main.omg as nested;\npublic machine value() -> u64 { |nested|::value() }",
        )
        .unwrap();
        fs::write(
            case.join("leaf/main.omg"),
            "use helper.omg;\npublic machine value() -> u64 { |helper|::one() }",
        )
        .unwrap();
        let value = if wrong { 2 } else { 1 };
        fs::write(
            case.join("leaf/helper.omg"),
            format!("public machine one() -> u64 {{ {value}u64 }}"),
        )
        .unwrap();
    }

    // Select the same interface on two targets. Only the Linux x86-64
    // request can discharge this Product's call on the requested target.
    fn write_provider(case: &Path, selection: Option<&str>) {
        let selected = selection.map_or_else(String::new, |provider| {
            format!(
                "Build::select_provider::<|app|::Value, |app|::{provider}>(builder, linux_x86_64);"
            )
        });
        fs::write(
            case.join("build.omg"),
            format!(
                r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "selected" }};
    Build::select_provider::<|app|::Value, |app|::First>(builder, linux_arm64);
    {selected}
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::start);
}}"#
            ),
        )
        .unwrap();
        fs::write(
            case.join("main.omg"),
            r#"boundary trait Value {
    machine get() -> u64 reaches none;
}
First satisfies Value {
    machine get() -> u64 { 23 }
}
Second satisfies Value {
    machine get() -> u64 { 29 }
}
public machine start() reaches Value crashes? Trap {
    transition Value::get() == 23u64 {
        true -> {},
        false -> { crash Trap; }
    }
}"#,
        )
        .unwrap();
    }

    fn child_provider_cases(dir: &Path, compilers: &[PathBuf]) -> usize {
        let mut failures = 0;
        // A leaf needs its own key before batch binding. A parent must also
        // keep its choice when the next Build reuses the activation workspace.
        for (name, nested, owner, selection, trap) in [
            ("leaf", false, "child", Some(("api", "First")), false),
            ("nested", true, "child", Some(("api", "Second")), true),
            ("imported", true, "leaf", Some(("api", "First")), false),
            (
                "separate",
                false,
                "child",
                Some(("implementation", "First")),
                true,
            ),
            (
                "separate-imported",
                true,
                "leaf",
                Some(("implementation", "First")),
                true,
            ),
            ("missing", true, "child", None, false),
        ] {
            for (index, cli) in compilers.iter().enumerate() {
                let case = dir.join(format!("child-provider-{name}-{index}"));
                let child = case.join("child");
                fs::create_dir_all(&child).unwrap();
                let dependency = if nested {
                    fs::create_dir(child.join("leaf")).unwrap();
                    fs::write(
                        child.join("leaf/build.omg"),
                        build_source("Package", "leaf", &[], None),
                    )
                    .unwrap();
                    r#"_ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "leaf" }));"#
                } else {
                    ""
                };
                let (directory, import, registration) = if owner == "leaf" {
                    (
                        child.join("leaf"),
                        "{leaf}/provider.omg",
                        r#"_ = Build::dependency(builder, child);
    let api_source: DependencyDescription = |dependency|::from_source(Source::Path { location: "child/leaf" });"#,
                    )
                } else {
                    (
                        child.clone(),
                        "provider.omg",
                        "let api_source: DependencyDescription = child;",
                    )
                };
                let api = format!("use {{{owner}}}/provider.omg as api;");
                fs::write(
                    case.join("build.omg"),
                    format!(r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
{api}
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "selected" }};
    let child: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "child" }});
    {registration}
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|api|::Value>(builder)];
    _ = |dependency|::add(builder, api_source, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::start);
}}"#),
                ).unwrap();
                fs::write(
                    case.join("main.omg"),
                    format!(
                        r#"{api}
public machine start() reaches |api|::Value crashes? Trap {{
    transition |api|::Value::get() == 23u64 {{
        true -> {{}},
        false -> {{ crash Trap; }}
    }}
}}"#
                    ),
                )
                .unwrap();
                fs::write(
                    directory.join("provider.omg"),
                    r#"public boundary trait Value {
    machine get() -> u64 reaches none;
}
public First satisfies Value {
    machine get() -> u64 { 23 }
}
public Second satisfies Value {
    machine get() -> u64 { 29 }
}"#,
                )
                .unwrap();
                // Only the child Build names this implementation file. Its
                // dependency alias is relative to the selecting package.
                // Both files have a First provider. Only this one traps the caller.
                let implementation = if let Some(("implementation", _)) = selection {
                    fs::write(
                        child.join("implementation.omg"),
                        format!(
                            "use {import} as api;\npublic First satisfies |api|::Value {{ machine get() -> u64 {{ 29 }} }}"
                        ),
                    )
                    .unwrap();
                    "use implementation.omg;"
                } else {
                    ""
                };
                let selected = selection.map_or_else(String::new, |(module, provider)| {
                    format!("Build::select_provider::<|api|::Value, |{module}|::{provider}>(builder, linux_x86_64);")
                });
                fs::write(
                    child.join("build.omg"),
                    format!(
                        r#"use {import} as api;
{implementation}
use {{omega}}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Package {{ name: "child" }};
    {dependency}
    {selected}
}}"#
                    ),
                )
                .unwrap();
                if selection.is_some() {
                    failures += calls(&case, cli, "build.omg", trap);
                    failures += interchange(&case, "build.omg", cli, compilers, trap);
                } else {
                    let output = run(
                        &case,
                        cli,
                        &["--check", "--target", "linux_x86_64", "build.omg"],
                    );
                    if output.status.code() != Some(1) || !message(&output).contains("no provider")
                    {
                        eprintln!("{cli:?} {name} child provider refusal failed: {output:?}");
                        failures += 1;
                    }
                }
            }
        }
        failures
    }

    fn provider_cases(dir: &Path, compilers: &[PathBuf]) -> usize {
        let mut failures = 0;
        for (name, selection) in [
            ("first", Some("First")),
            ("second", Some("Second")),
            ("missing", None),
        ] {
            let case = dir.join(format!("provider-{name}"));
            fs::create_dir(&case).unwrap();
            write_provider(&case, selection);
            for (index, cli) in compilers.iter().enumerate() {
                let output = run(
                    &case,
                    cli,
                    &["--check", "--target", "linux_x86_64", "build.omg"],
                );
                let ok = if selection.is_some() {
                    output.status.success()
                } else {
                    output.status.code() == Some(1) && message(&output).contains("provider")
                };
                if !ok {
                    eprintln!("{cli:?} provider {name} check failed: {output:?}");
                    failures += 1;
                }
                if let Some(provider) = selection {
                    let wrong = provider == "Second";
                    let source = case.join(format!("source-{index}"));
                    fs::create_dir(&source).unwrap();
                    for file in ["build.omg", "main.omg"] {
                        fs::copy(case.join(file), source.join(file)).unwrap();
                    }
                    failures += captured(&source, cli, &["build.omg"], wrong);
                    let Some(id) = publish_saved(&source, "build.omg", cli) else {
                        failures += 1;
                        continue;
                    };
                    for (reader, consumer) in compilers.iter().enumerate() {
                        failures += captured(
                            &saved_reader(&source, reader),
                            consumer,
                            &["--trusted-artifact", &id, "chain.psi"],
                            wrong,
                        );
                    }
                }
            }
        }
        failures
    }

    fn calls(dir: &Path, cli: &Path, source: &str, wrong: bool) -> usize {
        calls_with_library(dir, cli, source, wrong, None)
    }

    fn calls_with_library(
        dir: &Path,
        cli: &Path,
        source: &str,
        wrong: bool,
        library: Option<&Path>,
    ) -> usize {
        let psi = run_with_library(dir, cli, &["run", source], library);
        let build = run_with_library(
            dir,
            cli,
            &[
                "build",
                "--target",
                "linux_x86_64",
                "--build-dir",
                "build",
                source,
            ],
            library,
        );
        if !build.status.success() || !dir.join("build/omega-program").is_file() {
            eprintln!(
                "{cli:?} {dir:?} {source} expected a native image, got {build:?} and {psi:?}"
            );
            return 1;
        }
        let native = run(dir, &dir.join("build/omega-program"), &[]);
        let matched = if wrong {
            psi.status.code().is_some_and(|c| c > 0 && c != 124)
                && message(&psi).to_lowercase().contains("trap")
                && native.status.signal() == Some(libc::SIGILL)
        } else {
            psi.status.success() && native.status.success() && psi.stderr.is_empty()
        };
        if matched && native.stdout.is_empty() && native.stderr.is_empty() && psi.stdout.is_empty()
        {
            return 0;
        }
        eprintln!("{cli:?} {dir:?} {source} expected trap={wrong}, got {psi:?} and {native:?}");
        1
    }

    // A non-entry callable exposes the selected source owner without a
    // deployment policy. Keep emitted files outside the source directory.
    fn inspected_module(dir: &Path, cli: &Path, path: &str) -> Option<(String, Vec<u8>)> {
        let output = run(
            dir,
            cli,
            &[
                "psi",
                "inspect",
                "--machine",
                "compute",
                "--target",
                "linux_x86_64",
                "--output",
                path,
                "main.omg",
            ],
        );
        let report = String::from_utf8_lossy(&output.stdout);
        let fingerprint = report
            .lines()
            .find_map(|line| line.strip_prefix("psi program_fingerprint="))
            .filter(|id| id.len() == 64 && id.bytes().all(|byte| byte.is_ascii_hexdigit()));
        let artifact = fs::read(dir.join(path)).ok();
        match (fingerprint, artifact) {
            (Some(id), Some(bytes)) if output.status.success() && !bytes.is_empty() => {
                Some((id.to_owned(), bytes))
            }
            _ => {
                eprintln!("{dir:?} {cli:?} failed to inspect compute: {output:?}");
                None
            }
        }
    }

    fn source_identity(root: &Path, rust: &Path, hosted: &Path) -> usize {
        use std::os::unix::fs::PermissionsExt;

        let mut failures = 0;
        let mut baseline = None;
        let direct = "use helper.omg; machine compute(x: u64) -> u64 { |helper|::one(x) }\n";
        let nested =
            "use helper.omg; machine compute(x: u64) -> u64 { |helper|::one(|helper|::one(x)) }\n";
        // An entry without imports must also retain its logical filename.
        let standalone = "machine compute(x: u64) -> u64 { x }\n";
        // The declaration order differs from both the call order and
        // the order in which a stack would pop the siblings.
        let siblings = r#"machine compute(x: u64) -> u64 {
    outer(second(x))
    machine outer(v: u64) -> u64 {
        first(v)
        machine first(n: u64) -> u64 { n }
    }
    machine second(y: u64) -> u64 { y }
    machine third(z: u64) -> u64 { z }
}
"#;
        let caller_last =
            "machine one(x: u64) -> u64 { x } machine compute(x: u64) -> u64 { one(x) }\n";
        let cases = [
            ("import", direct, Some(0o644), false),
            ("unused", direct, Some(0o644), true),
            ("executable", direct, Some(0o755), false),
            // Only the outer call is in a suspension position.
            ("nested", nested, Some(0o644), false),
            ("standalone", standalone, None, false),
            ("caller-last", caller_last, None, false),
            ("siblings", siblings, None, false),
        ];
        for (case, source, helper_mode, unrelated) in cases {
            let dir = root.join(format!("identity-{case}/source"));
            fs::create_dir_all(&dir).unwrap();
            fs::write(dir.join("main.omg"), source).unwrap();
            if let Some(mode) = helper_mode {
                let helper = dir.join("helper.omg");
                fs::write(&helper, "public machine one(x: u64) -> u64 { x +% 1u64 }\n").unwrap();
                fs::set_permissions(&helper, fs::Permissions::from_mode(mode)).unwrap();
            }
            if unrelated {
                fs::write(dir.join("other.omg"), "machine other() {}\n").unwrap();
            }

            let reference = inspected_module(&dir, rust, "../rust.psi");
            let candidate = inspected_module(&dir, hosted, "../hosted.psi");
            let (Some((expected, artifact)), Some((actual, bytes))) = (reference, candidate) else {
                failures += 1;
                continue;
            };
            if actual != expected || bytes != artifact {
                eprintln!(
                    "{case}: Rust fingerprint {expected} ({} bytes), hosted {actual} ({} bytes)",
                    artifact.len(),
                    bytes.len()
                );
                failures += 1;
            }
            // Only changing a selected input should change the fingerprint.
            if let Some(base) = &baseline {
                let changed = &expected != base;
                if changed == unrelated {
                    eprintln!("{case}: unexpected source identity {expected}, baseline {base}");
                    failures += 1;
                }
            } else if case == "import" {
                baseline = Some(expected);
            }
        }
        if failures == 0 {
            println!(
                "All {} source inspection cases matched fingerprints and artifact bytes",
                cases.len()
            );
        }
        failures
    }

    fn publish_saved(dir: &Path, source: &str, producer: &Path) -> Option<String> {
        let emitted = run(
            dir,
            producer,
            &[
                "build",
                "--target",
                "linux_x86_64",
                "--emit-psi",
                "chain.psi",
                source,
            ],
        );
        let stdout = String::from_utf8_lossy(&emitted.stdout);
        let manifest = stdout
            .lines()
            .find_map(|line| line.strip_prefix("Psi manifest "))
            .filter(|id| id.len() == 64 && id.bytes().all(|b| b.is_ascii_hexdigit()));
        let artifact = dir.join("chain.psi");
        let Some(id) = manifest.filter(|_| emitted.status.success() && artifact.is_file()) else {
            eprintln!("{dir:?} {producer:?} failed to publish saved Psi: {emitted:?}");
            return None;
        };
        Some(id.to_owned())
    }

    // Each reader gets only the artifact and its published identity.
    fn saved_reader(dir: &Path, index: usize) -> PathBuf {
        let case = dir.join(format!("reader-{index}"));
        fs::create_dir(&case).unwrap();
        fs::copy(dir.join("chain.psi"), case.join("chain.psi")).unwrap();
        case
    }

    fn interchange(
        dir: &Path,
        source: &str,
        producer: &Path,
        compilers: &[PathBuf],
        wrong: bool,
    ) -> usize {
        let Some(ref id) = publish_saved(dir, source, producer) else {
            return 1;
        };
        let mut failures = 0;
        for (index, consumer) in compilers.iter().enumerate() {
            let case = saved_reader(dir, index);
            failures += captured(
                &case,
                consumer,
                &["--trusted-artifact", id, "chain.psi"],
                wrong,
            );
            let psi = run(
                &case,
                consumer,
                &["run", "--trusted-artifact", id, "chain.psi"],
            );
            let ok = if wrong {
                psi.status.code() == Some(203) && psi.stderr == b"Psi crash: Trap\n"
            } else {
                psi.status.success() && psi.stderr.is_empty()
            };
            if !ok || !psi.stdout.is_empty() {
                eprintln!("{case:?} {producer:?} -> {consumer:?} saved execution: {psi:?}");
                failures += 1;
            }
            let build = run(
                &case,
                consumer,
                &[
                    "--trusted-artifact",
                    id,
                    "--target",
                    "linux_x86_64",
                    "--build-dir",
                    "build",
                    "chain.psi",
                ],
            );
            let image = case.join("build/omega-program");
            if !build.status.success() || !image.is_file() {
                eprintln!("{case:?} {producer:?} -> {consumer:?} saved compilation: {build:?}");
                failures += 1;
                continue;
            }
            let native = run(&case, &image, &[]);
            let ok = if wrong {
                native.status.signal() == Some(libc::SIGILL)
            } else {
                native.status.success()
            };
            if !ok || !native.stdout.is_empty() || !native.stderr.is_empty() {
                eprintln!(
                    "{case:?} {producer:?} -> {consumer:?} saved native execution: {native:?}"
                );
                failures += 1;
            }
        }
        failures
    }

    fn self_host(stage_one: &Path, destination: &Path) {
        use sha2::{Digest, Sha256};
        use std::process::Stdio;

        fn launch(compiler: &Path, root: &Path, stage: u8) -> Vec<u8> {
            let version = run(root, compiler, &["--version"]);
            assert!(
                version.status.success()
                    && version.stdout.starts_with(b"omega ")
                    && String::from_utf8_lossy(&version.stdout).contains("; hosted)"),
                "Stage {stage} did not launch as a hosted compiler: {version:?}"
            );
            let bytes = fs::read(compiler).unwrap();
            println!(
                "Stage {stage} {compiler:?} sha256={:x}",
                Sha256::digest(&bytes)
            );
            bytes
        }

        // Refuse reuse so a successful exit without a new executable fails.
        let first = fs::canonicalize(stage_one).expect("Stage 1 compiler");
        let library = fs::canonicalize("source/library").expect("run from the repository root");
        fs::create_dir(destination).expect("supply a new output directory");
        let root = fs::canonicalize(destination).unwrap();
        let rebuild = |compiler: &Path, stage: u8| {
            let build = root.join(format!("stage-{stage}"));
            let status = Command::new("timeout")
                .arg("7200")
                .arg(compiler)
                .args(["build", "--target", "linux_x86_64", "--build-dir"])
                .arg(&build)
                .arg("source/application/build.omg")
                .env("OMEGA_LIBRARY_ROOT", &library)
                .stdin(Stdio::null())
                .status()
                .expect("run hosted compiler");
            assert!(
                status.success(),
                "{compiler:?} failed to build Stage {stage} ({status})"
            );
            let next = build.join("omega-program");
            assert!(next.is_file(), "Stage {stage} missing at {next:?}");
            let bytes = launch(&next, &root, stage);
            // Include the Trap twin so an empty successful image cannot pass.
            for wrong in [false, true] {
                let probe = root.join(format!("probe-{stage}-{wrong}"));
                fs::create_dir(&probe).unwrap();
                write_chain(&probe, 4, wrong);
                assert_eq!(calls(&probe, &next, "chain.omg", wrong), 0);
            }
            (next, bytes)
        };
        launch(&first, &root, 1);
        let (second, bytes) = rebuild(&first, 2);
        let (_, repeated) = rebuild(&second, 3);
        assert!(bytes == repeated, "Stage 2 and Stage 3 executables differ");
        println!("Stage 2 and Stage 3 are byte-identical and passed Psi and native execution");
    }

    let mut paths = env::args_os().skip(1).peekable();
    if paths.next_if(|arg| arg == "--self-host").is_some() {
        let args: Vec<_> = paths.map(PathBuf::from).collect();
        assert_eq!(
            args.len(),
            2,
            "supply the Stage 1 compiler and a new output directory"
        );
        return self_host(&args[0], &args[1]);
    }
    let saved = paths.next_if(|arg| arg == "--interchange").is_some();
    let supplied = !saved && paths.next_if(|arg| arg == "--supplied").is_some();
    let explicit_alias = supplied && paths.next_if(|arg| arg == "--explicit-alias").is_some();
    let args: Vec<_> = paths.map(|p| fs::canonicalize(p).unwrap()).collect();
    assert_eq!(args.len(), 2, "supply Rust and hosted compiler paths");
    assert_ne!(args[0], args[1]);
    let root = Scratch(env::temp_dir().join(format!("omega-parity-{}", std::process::id())));
    fs::create_dir(&root.0).unwrap();
    if supplied {
        let failures = supplied_packages(&root.0, &args, explicit_alias);
        assert_eq!(failures, 0, "supplied package checks failed");
        println!("All twelve supplied package checks passed");
        return;
    }
    let mut failures = 0;
    if saved {
        failures += source_identity(&root.0, &args[0], &args[1]);
    } else {
        let dir = root.0.join("source");
        fs::create_dir(&dir).unwrap();
        failures += entry_modules(&dir, &args);
        failures += source_diagnostics(&dir, &args);
        failures += preconditions(&dir, &args);
        failures += declaration_checks(&dir, &args);
        let dir = root.0.join("check-entry");
        fs::create_dir(&dir).unwrap();
        failures += check_entry_diagnostics(&dir, &args);
        let dir = root.0.join("predecessor");
        fs::create_dir(&dir).unwrap();
        failures += predecessor_settings(&dir, &args);
        let dir = root.0.join("check-products");
        fs::create_dir(&dir).unwrap();
        failures += check_products(&dir, &args);
        failures += provider_cases(&dir, &args);
        failures += child_provider_cases(&dir, &args);
        let dir = root.0.join("closed-packages");
        fs::create_dir(&dir).unwrap();
        failures += closed_packages(&dir, &args);
        failures += shared_bundle(&dir, &args);
        let dir = root.0.join("activation");
        fs::create_dir(&dir).unwrap();
        failures += activation_diagnostics(&dir, &args);
        let dir = root.0.join("successor");
        fs::create_dir(&dir).unwrap();
        failures += successor_diagnostics(&dir, &args);
        let dir = root.0.join("run-inputs");
        fs::create_dir(&dir).unwrap();
        failures += run_inputs(&dir, &args);
    }
    // The proof explanations can differ. Both compilers must identify the
    // same written exit, including a value forwarded through a local.
    let mut exits = [Vec::new(), Vec::new()];
    let mut publications = 0;
    for (index, cli) in args.iter().enumerate() {
        let dir = root.0.join(index.to_string());
        fs::create_dir(&dir).unwrap();
        if !saved {
            // Read the last element so a dropped field or a scalar placeholder
            // cannot pass as a default for the declared array.
            for expected in [0, 1] {
                let case = dir.join(format!("omitted-{expected}"));
                fs::create_dir(&case).unwrap();
                let source = format!(
                    r#"data Shape [copy] {{ value: u64; cases: [u64; 17]; }}
machine main() crashes? Trap {{
    let s: Shape = Shape {{ value: 23u64, .. }};
    transition s.cases[16] == {expected}u64 {{
        true -> {{}},
        false -> {{ crash Trap; }}
    }}
}}
"#
                );
                fs::write(case.join("main.omg"), source).unwrap();
                failures += captured(&case, cli, &["main.omg"], expected == 1);
            }
            let mut failed = 0;
            for wrong in [false, true] {
                let case = dir.join(format!("bound-{wrong}"));
                fs::create_dir(&case).unwrap();
                write_bound_application(&case, wrong, &[]);
                failed += calls(&case, cli, "build.omg", wrong);
            }
            failures += failed;
            println!(
                "{cli:?} {}/2 bound Application cases matched in Psi and native",
                2 - failed
            );
        }
        for depth in 4..=6 {
            for wrong in [false, true] {
                let case = dir.join(format!("calls-{depth}-{wrong}"));
                fs::create_dir(&case).unwrap();
                write_chain(&case, depth, wrong);
                if saved {
                    failures += interchange(&case, "chain.omg", cli, &args, wrong);
                    publications += 1;
                } else {
                    failures += calls(&case, cli, "chain.omg", wrong);
                    failures += captured(&case, cli, &["chain.omg"], wrong);
                }
            }
        }
        if saved {
            // Both writers must preserve the selected implementation. Only
            // the second provider trips the assertion in the entry machine.
            for provider in ["First", "Second"] {
                let case = dir.join(format!("provider-{provider}"));
                fs::create_dir(&case).unwrap();
                write_provider(&case, Some(provider));
                failures += interchange(&case, "build.omg", cli, &args, provider == "Second");
                publications += 1;
            }
            // Readers receive only the sealed application. No source or
            // dependency paths are supplied to either execution mode.
            for wrong in [false, true] {
                let case = dir.join(format!("nested-{wrong}"));
                for (name, deps) in [("left", &["leaf"][..]), ("leaf", &[][..])] {
                    let package = case.join(name);
                    fs::create_dir_all(&package).unwrap();
                    fs::write(
                        package.join("build.omg"),
                        build_source("Package", name, deps, None),
                    )
                    .unwrap();
                }
                let app = case.join("client");
                write_nested_application(&case, &app, wrong);
                failures += interchange(&app, "build.omg", cli, &args, wrong);
                publications += 1;
            }
            // A call with a proved argument must preserve the requirement
            // and its obligation when the reader has only the artifact.
            for wrong in [false, true] {
                let case = dir.join(format!("requires-{wrong}"));
                fs::create_dir(&case).unwrap();
                let expected = 3 + usize::from(wrong);
                fs::write(
                    case.join("chain.omg"),
                    format!(
                        "machine take(value: u64) -> u64 requires value <= 3u64 {{ value }}
machine main() crashes? Trap {{
    transition take(3u64) == {expected}u64 {{
        true -> {{}},
        false -> {{ crash Trap; }}
    }}
}}"
                    ),
                )
                .unwrap();
                failures += interchange(&case, "chain.omg", cli, &args, wrong);
                publications += 1;
            }
            continue;
        }
        write_chain(&dir, 4, false);
        failures += captured(
            &dir,
            cli,
            &[
                "--optional-build-input",
                "absent",
                "chain.omg",
                "--build-input",
                "chain.omg",
                "--build-args",
                "--build-input",
                "absent",
            ],
            false,
        );
        println!("{cli:?}: 6 call comparisons passed");
        let mut checked = 0;
        let mut check = |source: String, valid: bool| {
            fs::write(dir.join("proof.omg"), &source).unwrap();
            let result = run(&dir, cli, &["--check", "proof.omg"]);
            let diagnostic = message(&result);
            let ok = if valid {
                result.status.success()
            } else {
                if let Some(site) = proof_exit(&diagnostic) {
                    exits[index].push(site);
                    result.status.code() == Some(1)
                } else {
                    false
                }
            };
            if !ok {
                failures += 1;
                eprintln!(
                    "{cli:?} expected valid={valid}, got {} {diagnostic}\n{source}",
                    result.status
                );
            }
            checked += usize::from(ok);
        };
        for write in ["x = VALUE;", "mutable y: u64 = x; y = VALUE; x = y;"] {
            for (valid, value) in [(true, "3u64"), (false, "69u64")] {
                check(
                    format!(
                        "machine check_bound(b: bool8) -> u64 ensures result < 69u64 {{
    mutable x: u64 = match b {{ true -> 2u64, false -> 1u64 }};
    {} x
}}
machine main() {{}}",
                        write.replace("VALUE", value)
                    ),
                    valid,
                );
            }
        }
        for relation in ["<", ">"] {
            for write in [
                "x.offset = n;",
                "let y: @mutable R = @mutable x; y.offset = n;",
                "mutable y: R = x; y.offset = n; x = y;",
                "x = R { offset: n, ok: true };",
            ] {
                for (valid, post) in [(false, relation), (true, "==")] {
                    check(
                        format!(
                            "data R [copy] {{ offset: u64; ok: bool8; }}
machine check_bound(i: u64, j: u64, n: u64, b: bool8) -> R
    requires i {relation} n, j {relation} n
    ensures result.offset {post} n
{{
    mutable x: R = match b {{
        true -> R {{ offset: i, ok: true }},
        false -> R {{ offset: j, ok: false }}
    }};
    {write}
    x
}}
machine main() {{}}"
                        ),
                        valid,
                    );
                }
            }
        }
        println!("{cli:?}: {checked}/20 proof checks passed");
    }
    assert_eq!(failures, 0, "compiler parity failures");
    assert_eq!(exits[0], exits[1], "postcondition statement and location");
    if saved {
        let comparisons = publications * args.len();
        println!(
            "{publications} saved Psi publications passed all {comparisons} interpreter and native comparisons."
        );
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn main() {
    panic!("the execution matrix requires Linux x86-64");
}
