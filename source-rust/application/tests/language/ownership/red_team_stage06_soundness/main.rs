// Adversarial red-team test suite targeting Stage 06 soundness
// (`06_lowered-program-to-checked-program`): aliased `@mutable` borrows,
// use-after-move / double-move / linear drop, dangling tail borrows,
// stale slice/index/bound facts after mutation, disguised integer overflow,
// unranked mutual recursion cycles, and unauthorized service / `Unsafe` /
// `NativeBorrow` escapes.
//
// Every evil program MUST be soundly rejected with exit code 1 (ZERO exit-0
// escapes, ZERO ICEs/panics, and ZERO accidental parser/syntax typos), and
// every legal disjoint twin MUST compile and agree across Psi and native.

#[path = "../../../support/mod.rs"]
pub(crate) mod support;

#[path = "../../../support/program.rs"]
pub(crate) mod program;

mod aliasing;
mod cycles_and_escapes;
mod dangling;
mod integer_overflow;
mod moves;
mod stale_bounds;

use std::process::{Command, Output, Stdio};

fn assert_rejection_is_sound(case_name: &str, output: &Output, report: &str) {
    assert_ne!(
        output.status.code(),
        Some(0),
        "SOUNDNESS ESCAPE [{case_name}]: evil program was ACCEPTED (exit 0)!\n{report}"
    );
    assert_eq!(
        output.status.code(),
        Some(1),
        "COMPILER CRASH / NON-1 EXIT [{case_name}]: expected exit 1, got {:?}\n{report}",
        output.status.code()
    );
    for forbidden in [
        "panicked at",
        "internal compiler error",
        "ICE:",
        "RUST_BACKTRACE",
        "thread '",
    ] {
        assert!(
            !report.contains(forbidden),
            "COMPILER ICE [{case_name}]: diagnostic contained `{forbidden}`:\n{report}"
        );
    }
    for syntax_bug in [
        "unexpected token",
        "unterminated",
        "expected ",
        "syntax error",
    ] {
        assert!(
            !report.contains(syntax_bug),
            "TEST SYNTAX BUG [{case_name}]: evil program failed to parse (`{syntax_bug}`) instead of reaching semantic/Stage-06 checking:\n{report}"
        );
    }
}

pub(crate) fn assert_evil_rejected(case_name: &str, source: &str) {
    let (output, report) = program::invoke(source, &["--check"]);
    assert_rejection_is_sound(case_name, &output, &report);
}

pub(crate) fn assert_evil_project_rejected(
    case_name: &str,
    files: &[(&str, &str)],
    arguments: &[&str],
    inputs: &[&str],
) {
    let scratch = program::project::stage("omega-red-team", files);
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(arguments)
        .args(inputs)
        .current_dir(scratch.path())
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .stdin(Stdio::null())
        .output()
        .expect("omega must execute");
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_rejection_is_sound(case_name, &output, &report);
}

pub(crate) fn assert_legal_twin(_case_name: &str, source: &str) {
    program::assert_silent_return(source);
}

pub(crate) fn host_profile() -> &'static str {
    target::TargetProfile::host().target_name()
}
