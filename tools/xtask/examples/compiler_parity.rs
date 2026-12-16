//! Linux x86-64. Run with mbx run -p xtask --example compiler_parity -- [--interchange] <rust-cli> <hosted-cli>.
//! Use --interchange to test saved Psi in both directions instead of source calls and proofs.
//! A generic rejection does not establish that a proof obligation failed.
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
        Command::new("timeout")
            .arg("30")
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

    fn calls(dir: &Path, cli: &Path, depth: usize, wrong: bool) {
        let psi = run(dir, cli, &["run", "chain.omg"]);
        let build = run(
            dir,
            cli,
            &[
                "build",
                "--target",
                "linux_x86_64",
                "--build-dir",
                "build",
                "chain.omg",
            ],
        );
        assert!(
            build.status.success(),
            "{cli:?} depth {depth}: {}",
            message(&build)
        );
        let native = run(dir, &dir.join("build/omega-program"), &[]);
        if wrong {
            assert!(
                psi.status.code().is_some_and(|c| c > 0 && c != 124)
                    && message(&psi).to_lowercase().contains("trap"),
                "{psi:?}"
            );
            assert_eq!(native.status.signal(), Some(libc::SIGILL), "{native:?}");
        } else {
            assert!(
                psi.status.success() && native.status.success(),
                "{psi:?} {native:?}"
            );
        }
    }

    fn interchange(dir: &Path, producer: &Path, compilers: &[PathBuf], wrong: bool) -> usize {
        let emitted = run(
            dir,
            producer,
            &[
                "build",
                "--target",
                "linux_x86_64",
                "--emit-psi",
                "chain.psi",
                "chain.omg",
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
            return 1;
        };

        let mut failures = 0;
        for (index, consumer) in compilers.iter().enumerate() {
            // Give each reader only the artifact and its published identity.
            let case = dir.join(format!("reader-{index}"));
            fs::create_dir(&case).unwrap();
            fs::copy(&artifact, case.join("chain.psi")).unwrap();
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

    let mut paths = env::args_os().skip(1).peekable();
    let saved = paths.next_if(|arg| arg == "--interchange").is_some();
    let args: Vec<_> = paths.map(|p| fs::canonicalize(p).unwrap()).collect();
    assert_eq!(args.len(), 2, "supply Rust and hosted compiler paths");
    assert_ne!(args[0], args[1]);
    let root = Scratch(env::temp_dir().join(format!("omega-parity-{}", std::process::id())));
    fs::create_dir(&root.0).unwrap();
    let mut failures = 0;
    for (index, cli) in args.iter().enumerate() {
        let dir = root.0.join(index.to_string());
        fs::create_dir(&dir).unwrap();
        for depth in 4..=6 {
            for wrong in [false, true] {
                let case = dir.join(format!("calls-{depth}-{wrong}"));
                fs::create_dir(&case).unwrap();
                write_chain(&case, depth, wrong);
                if saved {
                    failures += interchange(&case, cli, &args, wrong);
                } else {
                    calls(&case, cli, depth, wrong);
                }
            }
        }
        if saved {
            continue;
        }
        println!("{cli:?}: 6 call comparisons passed");
        let mut checked = 0;
        let mut check = |source: String, valid: bool| {
            fs::write(dir.join("proof.omg"), &source).unwrap();
            let result = run(&dir, cli, &["--check", "proof.omg"]);
            let diagnostic = message(&result);
            let ok = if valid {
                result.status.success()
            } else {
                result.status.code() == Some(1)
                    && if index == 0 {
                        diagnostic.contains("cannot prove ensures contract")
                    } else {
                        diagnostic.contains("CHECK_REFUSAL_POSTCONDITION")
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
                        "machine check_bound(b: bool) -> u64 ensures result < 69u64 {{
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
                            "data R [copy] {{ offset: u64; ok: bool; }}
machine check_bound(i: u64, j: u64, n: u64, b: bool) -> R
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
    if saved {
        println!("12 saved Psi publications passed all 24 interpreter and native comparisons");
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn main() {
    panic!("the execution matrix requires Linux x86-64");
}
