//! Diff hygiene checks (retired corpus, frozen facts set, Python/swarm limits, measurements).

use std::collections::BTreeSet;
use std::path::Path;

use super::show_git_file;

/// The fixture corpus that was deleted from the repository; see tests/README.md.
const RETIRED_CORPUS_ROOT: &str = "tests/omega/";
/// Where a test keeps the few programs it reads.
const KEPT_FIXTURES_ROOT: &str = "tests/fixtures/";
const MEASUREMENTS_ROOT: &str = "wiki/drafts/measurements/";
const MEASUREMENT_LINE_LIMIT: usize = 300;

pub(super) fn diff_hygiene_violations(changes: &[(char, String)]) -> Vec<String> {
    // Git reports moves as deletions and additions here. Moving a directory
    // under tools/ may carry existing scripts with it.
    let deleted_python_paths: BTreeSet<&str> = changes
        .iter()
        .filter(|(status, path)| *status == 'D' && path.ends_with(".py"))
        .map(|(_, path)| path.as_str())
        .collect();
    let mut violations = Vec::new();
    for (status, path) in changes {
        if *status != 'A' {
            continue;
        }
        if path.starts_with(RETIRED_CORPUS_ROOT) {
            violations.push(format!(
                "{path}: {RETIRED_CORPUS_ROOT} is retired and nothing runs it (tests/README.md); keep a program a test needs beside that test, under its crate’s {KEPT_FIXTURES_ROOT}"
            ));
        } else if path.starts_with("tools/swarm/waves/") {
            violations.push(format!(
                "{path}: swarm wave state belongs in ignored build/swarm/<wave>/, not tools/swarm/waves/"
            ));
        } else if let Some(original_path) = path.strip_prefix("tools/")
            && path.ends_with(".py")
            && !deleted_python_paths.contains(original_path)
        {
            violations.push(format!(
                "{path}: Python repository tooling is retired; implement developer and CI tooling in Rust under `tools/xtask/` (`cargo xtask`)"
            ));
        }
    }
    violations
}

pub(super) fn measurement_violations(root: &Path, changes: &[(char, String)]) -> Vec<String> {
    let mut violations = Vec::new();
    for (status, path) in changes {
        if *status == 'A' && path.starts_with(MEASUREMENTS_ROOT) {
            if !path.ends_with(".md") {
                violations.push(format!(
                    "{path}: raw run data stays out of git. Commit a .md summary and link the data by a pinned commit, or keep it in the claim note"
                ));
            } else {
                let contents = match show_git_file(root, "HEAD", path) {
                    Ok(contents) => contents,
                    Err(error) => {
                        violations.push(error);
                        continue;
                    }
                };
                let lines = contents.lines().count();
                if lines > MEASUREMENT_LINE_LIMIT {
                    violations.push(format!(
                        "{path}: {lines} lines; a measurement summary is at most {MEASUREMENT_LINE_LIMIT}. Keep the numbers that decide something and link the raw data by a pinned commit"
                    ));
                }
            }
        }
    }
    violations
}
