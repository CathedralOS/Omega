// Effect-acknowledgement twins verifying that `Clock::sleep` requires a
// `blocks?`/`blocks` call-site marker (`wiki/spec/language/effects.md`).

#[path = "../../support/project.rs"]
mod project;
#[path = "../../support/mod.rs"]
mod support;

use std::path::{Path, PathBuf};

const MISSING_BLOCK: &str = "call may block and requires a `blocks?` or `blocks` acknowledgement";

fn fixture(relative: &str) -> PathBuf {
    support::repository_root().join(relative)
}

fn omega_check(directory: &Path) -> String {
    let output = project::omega(directory, &["--check", "--verbose", "main.omg"]);
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn an_unmarked_clock_sleep_is_refused() {
    let stderr = omega_check(&fixture(
        "source-rust/application/tests/fixtures/effects/fail/clock_sleep_unacknowledged",
    ));
    assert!(
        stderr.contains(&format!("{MISSING_BLOCK} in machine `entry_start`")),
        "{stderr}"
    );
}

// @Note: The positive fixture still stops later at an unrelated `Clock` failure
// shared by system `Clock` programs, so we only pin that the acknowledgement
// check itself accepts the marked call.
#[test]
fn a_marked_clock_sleep_passes_the_acknowledgement_check() {
    let stderr = omega_check(&fixture(
        "source-rust/application/tests/fixtures/effects/pass/clock_sleep_acknowledged",
    ));
    assert!(!stderr.contains(MISSING_BLOCK), "{stderr}");
}
