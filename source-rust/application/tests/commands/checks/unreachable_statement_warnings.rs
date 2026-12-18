// Verifies that `omega --check` emits one advisory unreachable-statement warning pointing at the first dead statement with a note locating the never-returning call (`wiki/spec/language/state_contracts.md`).

use super::{project, support};

#[test]
fn statements_after_a_call_that_never_returns_warn_once_and_compile() {
    let directory = support::repository_root()
        .join("source-rust/application/tests/fixtures/contracts/pass/statement_after_never_returning_call_exit");
    let output = project::omega(&directory, &["--check", "main.omg"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "the program compiles: {stderr}");
    let lines: Vec<&str> = stderr.lines().collect();
    let warnings: Vec<usize> = (0..lines.len())
        .filter(|line| lines[*line].starts_with("warning: "))
        .collect();
    let [warning] = warnings[..] else {
        panic!("one warning for two unreachable statements: {stderr}");
    };
    assert!(
        lines[warning].starts_with(
            "warning: unreachable statement in machine `main` state `entry`: the preceding expression never completes normally"
        ),
        "{stderr}"
    );
    // The first unreachable statement is on line 9 and the call on line 8.
    assert!(lines[warning + 1].contains("main.omg:9:"), "{stderr}");
    assert_eq!(
        lines[warning + 2],
        "note: this expression cannot complete normally"
    );
    assert!(lines[warning + 3].ends_with("main.omg:8:5"), "{stderr}");
}
