/*
Support module for `samples`: groups and ranks failed samples from a `--out`
JSON gate report by their normalized first diagnostic line (`--summarize`).
*/

use std::collections::BTreeMap;
use std::{fs, path::Path};

#[derive(serde::Deserialize)]
struct Report {
    commit: String,
    target: String,
    mode: String,
    samples: Vec<Row>,
}

#[derive(serde::Deserialize)]
struct Row {
    sample: String,
    result: String,
    detail: String,
}

pub(crate) fn diagnostic(detail: &str) -> String {
    let first = detail
        .lines()
        .find_map(|line| {
            let line = line
                .trim()
                .strip_prefix("refused without a verdict: ")
                .unwrap_or(line.trim());
            line.strip_prefix("error:").map(str::trim)
        })
        .or_else(|| detail.lines().next())
        .unwrap_or("")
        .trim();
    // Compiler diagnostics quote program-specific names in backticks. Keep
    // literal numbers (exit codes, bounds) so different outcomes stay visible.
    let mut key = String::new();
    let mut fragments = first.split('`');
    key.push_str(fragments.next().unwrap_or_default());
    while fragments.next().is_some() {
        key.push_str("<name>");
        if let Some(text) = fragments.next() {
            key.push_str(text);
        }
    }
    key
}

pub(super) fn summarize(path: &Path) -> Result<(), String> {
    let file = fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let report: Report = serde_json::from_reader(std::io::BufReader::new(file))
        .map_err(|e| format!("{}: {e}", path.display()))?;
    let mut groups = BTreeMap::new();
    let mut failures = 0;
    for row in &report.samples {
        if row.result == "fail" {
            let group = groups
                .entry(diagnostic(&row.detail))
                .or_insert((0usize, &row.sample));
            group.0 += 1;
            failures += 1;
        }
    }
    let mut groups: Vec<_> = groups.into_iter().collect();
    groups.sort_by_key(|(_, (count, _))| std::cmp::Reverse(*count));
    println!(
        "{} {} {}: {failures} failed of {} samples",
        report.commit,
        report.target,
        report.mode,
        report.samples.len()
    );
    println!("count\tfirst diagnostic or gate failure\texample");
    for (message, (count, example)) in groups {
        println!("{count}\t{message}\t{example}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn summary_requires_a_mode() {
        let report = r#"{"commit":"abc","target":"linux_x86_64","check_only":false,"samples":[]}"#;
        assert!(serde_json::from_str::<Report>(report).is_err());
    }

    #[test]
    fn groups_names_across_gate_phases_and_keeps_exit_codes() {
        let wrapped =
            "update failed for package `x`\n  error: unknown type `X`\n  error: another cause";
        assert_eq!(
            diagnostic(wrapped),
            diagnostic("refused without a verdict: error: unknown type `Y`")
        );
        assert_ne!(
            diagnostic("expected exit 1, got 2"),
            diagnostic("expected exit 1, got 3")
        );
    }
}
