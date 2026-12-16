//! One scalar source, four independent executions. Successful cases trap on
//! any wrong answer. The failing twin ensures traps cannot pass as returns.
use super::{project, support};
use project_build::observations::{ProcessExitObservation as Exit, trap_presentation};
use std::path::Path;
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};
use target::TargetProfile;

fn build_pair(root: &Path, host: TargetProfile) -> Output {
    project::omega(
        root,
        &[
            "build",
            "--target",
            host.target_name(),
            "--target",
            "alpha_bootstrap",
            "--build-dir",
            "out",
            "main.omg",
        ],
    )
}

// A broken jump, return address or register restore can spin forever. The
// fixtures do no I/O, so require empty streams and the exact termination.
fn check_execution(case: &str, root: &Path, command: &mut Command, expected: Exit) {
    let mut child = command
        .current_dir(root)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|error| panic!("{case}: {command:?}: {error}"));
    let deadline = Instant::now() + Duration::from_secs(30);
    while child.try_wait().unwrap().is_none() {
        if Instant::now() >= deadline {
            let _ = child.kill();
            child.wait().unwrap();
            panic!("{case}: {command:?} did not terminate");
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    let output = child.wait_with_output().unwrap();
    assert_eq!(
        Exit::observe(&output.status),
        expected,
        "{case}: {command:?}: {output:?}"
    );
    assert!(
        output.stdout.is_empty() && output.stderr.is_empty(),
        "{case}: {command:?}: {output:?}"
    );
}

fn check_native(case: &str, root: &Path, host: TargetProfile, trap: bool) {
    let executable = root
        .join("out")
        .join(host.target_name())
        .join(format!("omega-program{}", std::env::consts::EXE_SUFFIX));
    let expected = if trap {
        trap_presentation(host).unwrap()
    } else {
        Exit::Exited(0)
    };
    check_execution(case, root, &mut Command::new(executable), expected);
}

fn check_tape(case: &str, root: &Path, trap: bool) {
    let repo = support::repository_root();
    let tape = root.join("out/alpha_bootstrap/omega-program.tape");
    let reference = repo.join("tests/bootstrap/interpreted/alpha/reference/alpha_ref.py");
    let python = if cfg!(windows) { "python" } else { "python3" };
    check_execution(
        case,
        root,
        Command::new(python).arg(reference).arg(&tape),
        Exit::Exited(if trap { 132 } else { 0 }),
    );

    // The bootstrap helper selects and authenticates the host's audited seed,
    // including the platform-specific tape hole and signing requirements.
    let seed = root.join(format!("seed{}", std::env::consts::EXE_SUFFIX));
    let stamp = Command::new("sh")
        .current_dir(repo)
        .args([
            "-ec",
            r#"
. ./tools/bootstrap/alpha/seed_env.sh
[ "$ALPHA_SEED_EXECUTABLE" = 1 ] || exit 77
stamp_seed "$1" "bootstrap/alpha/$ALPHA_SEED" "$2"
"#,
            "stamp-alpha",
        ])
        .arg(&tape)
        .arg(&seed)
        .stdin(Stdio::null())
        .output()
        .expect("run the bootstrap seed stamper");
    if stamp.status.code() == Some(77) {
        return;
    }
    assert!(stamp.status.success(), "{case}: {stamp:?}");
    // Alpha seeds use SIGILL on Unix, including arm64 macOS, and
    // STATUS_ILLEGAL_INSTRUCTION on Windows.
    let expected = match (trap, cfg!(windows)) {
        (false, _) => Exit::Exited(0),
        (true, true) => Exit::Exited(0xc000001du32 as i32),
        (true, false) => Exit::Signaled(4),
    };
    check_execution(case, root, &mut Command::new(seed), expected);
}

#[test]
fn alpha_matches_psi_and_native_for_scalar_programs() {
    let Some(host) = TargetProfile::host_if_supported() else {
        return;
    };
    for (case, program, trap) in [
        ("alpha-control-flow", CONTROL_FLOW, false),
        ("alpha-spill-across-calls", PRESSURE, false),
        ("alpha-intentional-trap", INTENTIONAL_TRAP, true),
    ] {
        let directory = project::stage(case, &[("main.omg", program)]);
        let root = directory.path();
        let psi = project::omega(
            root,
            &[
                "run",
                "--target",
                "alpha_bootstrap",
                "--psi-work-budget",
                "100000",
                "main.omg",
            ],
        );
        assert_eq!(
            psi.status.code(),
            Some(if trap { 203 } else { 0 }),
            "{case}: {psi:?}"
        );
        assert!(psi.stdout.is_empty(), "{case}: {psi:?}");
        assert_eq!(
            String::from_utf8_lossy(&psi.stderr).trim_end(),
            if trap { "Psi crash: Trap" } else { "" },
            "{case}: {psi:?}"
        );

        let build = build_pair(root, host);
        assert!(build.status.success(), "{case}: {build:?}");
        check_native(case, root, host, trap);
        check_tape(case, root, trap);
    }
}

#[test]
fn ninth_argument_rejects_only_alpha_without_publishing_a_tape() {
    let Some(host) = TargetProfile::host_if_supported() else {
        return;
    };
    let case = "alpha-call-arity";
    let directory = project::stage(case, &[("main.omg", NINE_ARGUMENTS)]);
    let root = directory.path();
    let result = build_pair(root, host);
    assert_eq!(result.status.code(), Some(1), "{result:?}");
    assert!(
        String::from_utf8_lossy(&result.stdout).contains("target alpha_bootstrap failed"),
        "{result:?}"
    );
    assert!(
        !root.join("out/alpha_bootstrap/omega-program.tape").exists(),
        "{result:?}"
    );
    check_native(case, root, host, false);
}

const CONTROL_FLOW: &str = r#"
machine expect(value: bool) crashes? Trap {
    transition value {
        true -> {},
        false -> { crash Trap; }
    }
}

machine difference(a: u64, b: u64) -> u64 { a -% b }

machine reversed(a: u64, b: u64) -> u64 {
    difference(b, a)
}

machine combined(left: u64, right: u64) -> u64 {
    let delta: u64 = reversed(left, right);
    delta +% difference(right, left)
}

machine triangular(n: u64, sum: u64) -> u64
    terminates by n
{
    transition n == 0 {
        true -> sum,
        false -> triangular(n - 1, sum +% n)
    }
}

machine alternating() -> u64 {
    walk(7, 3, 5, 0)

    machine walk(n: u64, a: u64, b: u64, total: u64) -> u64
        terminates by n
    {
        let digit: u64 = match n > 3 {
            true -> a,
            false -> b
        };
        transition n == 0 {
            true -> total,
            false -> walk(n - 1, b, a, total *% 3u64 +% digit)
        }
    }
}

machine widen(value: i8) -> i64 { value as i64 }
machine below(value: i8, limit: i16) -> bool { value < limit }
machine negate(value: bool) -> bool { !value }

machine main() crashes? Trap {
    mutable signed: i8 = 127i8;
    signed = signed +% 1i8;
    expect(below(signed, 0i16));
    expect(widen(signed) == -128i64);
    expect(-7i64 / 2i64 == -3i64);
    expect(-7i64 % 2i64 == -1i64);
    expect(negate(false));
    expect(!below(55i8, 55i16));
    expect(55i8 <= 55i8);
    expect(0u8 -% 1u8 == 255u8);
    expect(8u8 *% 32u8 == 0u8);
    expect(!(18446744073709551615u64 < 1u64));
    expect(combined(9, 11) == 4);
    expect(triangular(9, 0) == 45);
    expect(alternating() == 3839);
}
"#;

// Evaluating the innermost eight arguments keeps two groups of seven
// outer operands live. Their weighted positions also detect permutations.
const PRESSURE: &str = r#"
machine combine(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64) -> u64 {
    a +% 2u64 *% b +% 3u64 *% c +% 4u64 *% d +% 5u64 *% e +% 6u64 *% f +% 7u64 *% g +% 8u64 *% h
}

machine pressure(n: u64) -> u64 {
    combine(n +% 1, n +% 2, n +% 3, n +% 4, n +% 5, n +% 6, n +% 7,
        combine(n +% 8, n +% 9, n +% 10, n +% 11, n +% 12, n +% 13, n +% 14,
            combine(n +% 15, n +% 16, n +% 17, n +% 18, n +% 19, n +% 20, n +% 21, n +% 22)))
}

machine main() crashes? Trap {
    transition pressure(3) == 55808 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;

const INTENTIONAL_TRAP: &str = r#"
machine below(value: i8, limit: i16) -> bool {
    value < limit
}

machine main() crashes? Trap {
    mutable value: i8 = 127i8;
    value = value +% 1i8;
    transition below(value, 0i16) {
        false -> {},
        true -> { crash Trap; }
    }
}
"#;

const NINE_ARGUMENTS: &str = r#"
machine too_many(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, i: u64) -> u64 {
    a +% b +% c +% d +% e +% f +% g +% h +% i
}

machine main() crashes? Trap {
    transition too_many(1, 2, 3, 4, 5, 6, 7, 8, 9) == 45 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
