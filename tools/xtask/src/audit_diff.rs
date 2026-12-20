/*
Produces a compact, zero-prose Markdown review packet (`mbx xtask audit-diff`)
for human inspection or cross-model auditing.

Given a merge base (`pr_diff_base` against `--base` or `origin/main`), we
assemble three sections:
1. Branch freshness vs. `--target` and any files modified on both sides since
   the merge base (stale-target / collision risk).
2. Mechanical risk summary: numstat size, touched crate/area directories,
   sensitive verification paths (tests, samples, ratchets, workflows),
   anti-cheat hits (`rules::scan_rust_anticheat`), newly added production
   `unsafe` keywords outside `#[cfg(test)]` modules, and (unless
   `--skip-gates`) live `check-rules` / `check-boundary` verdicts obtained by
   re-invoking `current_exe()`.
3. Raw unified diff excluding `Cargo.lock`, capped to `--max-diff-lines`
   (default 2,000) unless `--no-diff` is set.
*/

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use crate::repo_root;
use crate::repository::git;
use crate::rules::{
    is_product_rel_path, pr_diff_base, rust_unified_diff, scan_rust_anticheat,
    strip_line_comments_and_strings, test_module_line_ranges,
};

const DEFAULT_MAX_DIFF_LINES: usize = 2_000;

fn usage() -> &'static str {
    "\
usage: cargo xtask audit-diff [options]

Produce a compact review packet (freshness, overlap with origin/main, risk table,
gate verdicts, and raw diff without worker prose) for human or cross-model review.

options:
  --base <rev>            Base revision or merge-base target (default: origin/main)
  --target <rev>          Upstream ref for stale-main overlap check (default: origin/main)
  --out <path>            Write packet to <path> instead of stdout
  --max-diff-lines <N>    Cap raw diff output to N lines (default: 2000)
  --no-diff               Emit freshness, risk table, and gates only (omit raw diff)
  --skip-gates            Do not run check-rules and check-boundary subprocess checks"
}

#[derive(Debug)]
struct AuditArgs {
    base: Option<String>, // Explicit base revision; `None` resolves merge-base against `origin/main`.
    target: String, // Upstream ref checked for stale-main file overlap (default `"origin/main"`).
    out: Option<PathBuf>, // Write packet to this file instead of stdout.
    max_diff_lines: usize, // Cap on raw unified diff lines emitted in section 3.
    no_diff: bool,  // Omit section 3 (raw diff) entirely.
    skip_gates: bool, // Skip re-invoking `check-rules` and `check-boundary`.
}

impl Default for AuditArgs {
    fn default() -> Self {
        Self {
            base: None,
            target: "origin/main".to_owned(),
            out: None,
            max_diff_lines: DEFAULT_MAX_DIFF_LINES,
            no_diff: false,
            skip_gates: false,
        }
    }
}

fn parse_args(args: &[String]) -> Result<AuditArgs, String> {
    let mut parsed = AuditArgs::default();
    let mut argument_index = 0;
    while argument_index < args.len() {
        match args[argument_index].as_str() {
            "--base" => {
                argument_index += 1;
                parsed.base = Some(
                    args.get(argument_index)
                        .cloned()
                        .ok_or("missing value for `--base`")?,
                );
            }
            "--target" => {
                argument_index += 1;
                parsed.target = args
                    .get(argument_index)
                    .cloned()
                    .ok_or("missing value for `--target`")?;
            }
            "--out" => {
                argument_index += 1;
                parsed.out = Some(PathBuf::from(
                    args.get(argument_index)
                        .ok_or("missing value for `--out`")?,
                ));
            }
            "--max-diff-lines" => {
                argument_index += 1;
                let raw = args
                    .get(argument_index)
                    .ok_or("missing value for `--max-diff-lines`")?;
                parsed.max_diff_lines = raw
                    .parse::<usize>()
                    .map_err(|_| format!("--max-diff-lines: `{raw}` is not a valid integer"))?;
            }
            "--no-diff" => parsed.no_diff = true,
            "--skip-gates" => parsed.skip_gates = true,
            other => return Err(format!("unknown argument `{other}`")),
        }
        argument_index += 1;
    }
    Ok(parsed)
}

#[derive(Debug, Default)]
struct NumStatSummary {
    files: Vec<String>,
    added: usize,
    deleted: usize,
}

fn parse_numstat(raw: &str) -> NumStatSummary {
    let mut summary = NumStatSummary::default();
    for line in raw.lines() {
        let mut parts = line.split('\t');
        let (Some(add_s), Some(del_s), Some(path)) = (parts.next(), parts.next(), parts.next())
        else {
            continue;
        };
        summary.added += add_s.parse::<usize>().unwrap_or(0);
        summary.deleted += del_s.parse::<usize>().unwrap_or(0);
        summary.files.push(path.to_owned());
    }
    summary
}

fn is_sensitive_verification_path(path: &str) -> bool {
    path.starts_with("tools/ratchets/")
        || path.starts_with(".github/workflows/")
        || path.starts_with("samples/")
        || path.contains("/tests/")
        || path.starts_with("tests/")
        || !is_product_rel_path(path)
}

fn area_for_path(root: &Path, rel: &str) -> String {
    let mut cur = Path::new(rel).parent();
    while let Some(dir) = cur {
        if dir.as_os_str().is_empty() {
            break;
        }
        if root.join(dir).join("Cargo.toml").is_file() {
            return dir.to_string_lossy().replace('\\', "/");
        }
        cur = dir.parent();
    }
    let parts: Vec<&str> = rel.split('/').collect();
    if parts.len() >= 2 {
        format!("{}/{}", parts[0], parts[1])
    } else {
        rel.to_owned()
    }
}

/// Flag newly added `unsafe ` blocks/functions in production Rust diffs
/// outside string literals, comments, and `#[cfg(test)]` modules.
fn scan_added_unsafe(root: Option<&Path>, unified_diff: &str) -> Vec<String> {
    let mut hits = Vec::new();
    let mut current_file: Option<String> = None;
    let mut current_line = 0usize;
    let mut test_ranges_cache: BTreeMap<String, Vec<(usize, usize)>> = BTreeMap::new();

    for raw in unified_diff.lines() {
        if let Some(path) = raw.strip_prefix("+++ b/") {
            current_file = Some(path.to_owned());
            continue;
        }
        if raw.starts_with("+++ ") || raw.starts_with("--- ") {
            continue;
        }
        if raw.starts_with("@@ ") {
            if let Some(plus) = raw.find('+') {
                let digits: String = raw[plus + 1..]
                    .chars()
                    .take_while(|c| c.is_ascii_digit())
                    .collect();
                if let Ok(start) = digits.parse() {
                    current_line = start;
                }
            }
            continue;
        }
        let Some(added) = raw.strip_prefix('+') else {
            if raw.starts_with(' ') {
                current_line += 1;
            }
            continue;
        };
        let line_no = current_line;
        current_line += 1;

        let Some(file) = current_file.as_deref() else {
            continue;
        };
        if !file.ends_with(".rs") || !is_product_rel_path(file) {
            continue;
        }
        let code = strip_line_comments_and_strings(added);
        if has_unsafe_keyword(&code) {
            let in_test_mod = if let Some(repo) = root {
                let ranges = test_ranges_cache.entry(file.to_owned()).or_insert_with(|| {
                    fs::read_to_string(repo.join(file))
                        .map(|text| test_module_line_ranges(&text))
                        .unwrap_or_default()
                });
                ranges
                    .iter()
                    .any(|&(lo, hi)| line_no >= lo && line_no <= hi)
            } else {
                false
            };
            if !in_test_mod {
                hits.push(format!(
                    "{file}:{line_no}: added `unsafe` in production code"
                ));
            }
        }
    }
    hits
}

fn has_unsafe_keyword(code: &str) -> bool {
    let bytes = code.as_bytes();
    let unsafe_keyword = b"unsafe";
    let mut byte_index = 0usize;
    while byte_index + unsafe_keyword.len() <= bytes.len() {
        if &bytes[byte_index..byte_index + unsafe_keyword.len()] == unsafe_keyword {
            let has_leading_boundary = byte_index == 0
                || !(bytes[byte_index - 1].is_ascii_alphanumeric()
                    || bytes[byte_index - 1] == b'_');
            let after_byte = bytes.get(byte_index + unsafe_keyword.len()).copied();
            let has_trailing_boundary =
                after_byte.is_none_or(|byte| !(byte.is_ascii_alphanumeric() || byte == b'_'));
            if has_leading_boundary && has_trailing_boundary {
                return true;
            }
        }
        byte_index += 1;
    }
    false
}

fn run_self_subcommand(root: &Path, sub_args: &[&str]) -> (bool, String) {
    let Ok(exe) = std::env::current_exe() else {
        return (false, "cannot locate current xtask binary".to_owned());
    };
    match Command::new(exe)
        .current_dir(root)
        .args(sub_args)
        .stdin(Stdio::null())
        .output()
    {
        Ok(out) => {
            let ok = out.status.success();
            let mut combined = String::new();
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            if !stdout.trim().is_empty() {
                combined.push_str(stdout.trim());
            }
            if !stderr.trim().is_empty() {
                if !combined.is_empty() {
                    combined.push('\n');
                }
                combined.push_str(stderr.trim());
            }
            (ok, combined)
        }
        Err(e) => (false, format!("spawn failed: {e}")),
    }
}

fn build_packet(root: &Path, args: &AuditArgs) -> Result<String, String> {
    let base_rev = pr_diff_base(root, args.base.as_deref())?;
    let head_rev = git(root, &["rev-parse", "--short=12", "HEAD"])?
        .trim()
        .to_owned();
    let short_base = &base_rev[..base_rev.len().min(12)];

    let ahead_count: usize = git(root, &["rev-list", "--count", &format!("{base_rev}..HEAD")])?
        .trim()
        .parse()
        .unwrap_or(0);
    let target_ahead: Option<usize> = git(
        root,
        &[
            "rev-list",
            "--count",
            &format!("{base_rev}..{}", args.target),
        ],
    )
    .ok()
    .and_then(|s| s.trim().parse().ok());

    let numstat_raw = git(root, &["diff", "--numstat", &base_rev, "HEAD"])?;
    let stats = parse_numstat(&numstat_raw);
    let branch_files: BTreeSet<&str> = stats.files.iter().map(String::as_str).collect();

    let overlaps: Vec<String> = match git(root, &["diff", "--name-only", &base_rev, &args.target]) {
        Ok(raw) => raw
            .lines()
            .filter(|p| !p.is_empty() && branch_files.contains(p))
            .map(ToOwned::to_owned)
            .collect(),
        Err(_) => Vec::new(),
    };

    let areas: BTreeSet<String> = stats.files.iter().map(|f| area_for_path(root, f)).collect();
    let sensitive: Vec<&str> = stats
        .files
        .iter()
        .filter(|f| is_sensitive_verification_path(f))
        .map(String::as_str)
        .collect();

    let anticheat_hits = scan_rust_anticheat(root, &base_rev)?;
    let rust_diff = rust_unified_diff(root, &base_rev)?;
    let unsafe_hits = scan_added_unsafe(Some(root), &rust_diff);

    let mut out = String::new();
    let _ = writeln!(out, "# Audit Diff Packet\n");
    let _ = writeln!(out, "## 1. Branch freshness & upstream overlap\n");
    let _ = writeln!(out, "| Field | Value |");
    let _ = writeln!(out, "|---|---|");
    let _ = writeln!(out, "| HEAD | `{head_rev}` |");
    let _ = writeln!(out, "| Merge base | `{short_base}` |");
    let _ = writeln!(out, "| Branch commits ahead | {ahead_count} |");
    let _ = writeln!(
        out,
        "| `{}` commits since base | {} |",
        args.target,
        target_ahead.map_or_else(|| "unavailable".to_owned(), |n| n.to_string())
    );
    let _ = writeln!(
        out,
        "| Overlapping files with `{}` | {} |",
        args.target,
        if overlaps.is_empty() {
            "0 (clean)".to_owned()
        } else {
            format!("{} (STALE / COLLISION RISK)", overlaps.len())
        }
    );
    if !overlaps.is_empty() {
        let _ = writeln!(
            out,
            "\nOverlapping paths modified on both branch and `{}`:",
            args.target
        );
        for p in &overlaps {
            let _ = writeln!(out, "- `{p}`");
        }
    }

    let _ = writeln!(out, "\n## 2. Mechanical risk summary\n");
    let _ = writeln!(out, "| Signal | Result |");
    let _ = writeln!(out, "|---|---|");
    let _ = writeln!(
        out,
        "| Diff size | {} file(s), +{} / -{} lines |",
        stats.files.len(),
        stats.added,
        stats.deleted
    );
    let _ = writeln!(
        out,
        "| Touched crates / areas ({}) | {} |",
        areas.len(),
        if areas.is_empty() {
            "(none)".to_owned()
        } else {
            areas
                .iter()
                .map(|a| format!("`{a}`"))
                .collect::<Vec<_>>()
                .join(", ")
        }
    );
    let _ = writeln!(
        out,
        "| Tests / fixtures / ratchets / workflows touched | {} |",
        sensitive.len()
    );
    let _ = writeln!(
        out,
        "| Anti-cheat hits (ignore/allow) | {} |",
        anticheat_hits.len()
    );
    let _ = writeln!(
        out,
        "| Production `unsafe` additions | {} |",
        unsafe_hits.len()
    );

    if !args.skip_gates {
        let (rules_ok, rules_msg) =
            run_self_subcommand(root, &["check-rules", "--base", &base_rev]);
        let (bound_ok, bound_msg) = run_self_subcommand(root, &["check-boundary"]);
        let _ = writeln!(
            out,
            "| `check-rules` | {} |",
            if rules_ok { "PASS" } else { "FAIL" }
        );
        let _ = writeln!(
            out,
            "| `check-boundary` | {} |",
            if bound_ok { "PASS" } else { "FAIL" }
        );
        if !rules_ok {
            let _ = writeln!(out, "\n### `check-rules` output\n```\n{rules_msg}\n```");
        }
        if !bound_ok {
            let _ = writeln!(out, "\n### `check-boundary` output\n```\n{bound_msg}\n```");
        }
    }

    if !sensitive.is_empty() {
        let _ = writeln!(
            out,
            "\n### Verification / ratchet / workflow files modified"
        );
        for p in &sensitive {
            let _ = writeln!(out, "- `{p}`");
        }
    }
    if !anticheat_hits.is_empty() {
        let _ = writeln!(out, "\n### Anti-cheat flags");
        for h in &anticheat_hits {
            let _ = writeln!(out, "- {h}");
        }
    }
    if !unsafe_hits.is_empty() {
        let _ = writeln!(out, "\n### Production `unsafe` additions");
        for h in &unsafe_hits {
            let _ = writeln!(out, "- {h}");
        }
    }

    if !args.no_diff {
        let raw_diff = git(
            root,
            &[
                "diff",
                "--no-color",
                &base_rev,
                "HEAD",
                "--",
                ".",
                ":(exclude)Cargo.lock",
            ],
        )?;
        let lines: Vec<&str> = raw_diff.lines().collect();
        let _ = writeln!(out, "\n## 3. Raw diff (excluding `Cargo.lock`)\n");
        let _ = writeln!(out, "```diff");
        for line in lines.iter().take(args.max_diff_lines) {
            let _ = writeln!(out, "{line}");
        }
        if lines.len() > args.max_diff_lines {
            let omitted = lines.len() - args.max_diff_lines;
            let _ = writeln!(
                out,
                "... [truncated {omitted} lines; pass --max-diff-lines {} for full diff]",
                lines.len()
            );
        }
        let _ = writeln!(out, "```");
    }

    Ok(out)
}

pub fn run(args: &[String]) -> Result<(), u8> {
    if args.iter().any(|a| matches!(a.as_str(), "-h" | "--help")) {
        println!("{}", usage());
        return Ok(());
    }
    let parsed = parse_args(args).map_err(|e| {
        eprintln!("audit-diff: {e}\n\n{}", usage());
        2u8
    })?;
    let root = repo_root()?;
    let packet = build_packet(&root, &parsed).map_err(|e| {
        eprintln!("audit-diff: {e}");
        1u8
    })?;
    if let Some(out_path) = &parsed.out {
        if let Some(parent) = out_path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent).map_err(|e| {
                eprintln!("audit-diff: create dir {}: {e}", parent.display());
                1u8
            })?;
        }
        fs::write(out_path, &packet).map_err(|e| {
            eprintln!("audit-diff: write {}: {e}", out_path.display());
            1u8
        })?;
        println!(
            "audit-diff: wrote {} bytes to {}",
            packet.len(),
            out_path.display()
        );
        Ok(())
    } else {
        crate::write_status(|w| w.write_all(packet.as_bytes()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numstat_and_unsafe_scanner_parse_expected_signals() {
        let stats = parse_numstat(
            "12\t3\tsource-rust/foo.rs\n-\t-\tbinary.png\n5\t0\ttools/ratchets/cache_state.txt\n",
        );
        assert_eq!(stats.added, 17);
        assert_eq!(stats.deleted, 3);
        assert_eq!(stats.files.len(), 3);
        assert!(is_sensitive_verification_path(
            "tools/ratchets/cache_state.txt"
        ));
        assert!(!is_sensitive_verification_path("source-rust/foo.rs"));

        let diff = "\
diff --git a/source-rust/foo.rs b/source-rust/foo.rs
--- a/source-rust/foo.rs
+++ b/source-rust/foo.rs
@@ -1,0 +1,5 @@
+unsafe fn sneaky() {}
+// unsafe comment does not count
+let s = \"unsafe string does not count\";
+fn safe_unsafe_ident() {}
+let x = unsafe { 1 };
diff --git a/source-rust/tests/ok.rs b/source-rust/tests/ok.rs
--- a/source-rust/tests/ok.rs
+++ b/source-rust/tests/ok.rs
@@ -1,0 +1,1 @@
+unsafe { 1 };
";
        let hits = scan_added_unsafe(None, diff);
        assert_eq!(hits.len(), 2, "{hits:?}");
        assert!(hits[0].contains("source-rust/foo.rs:1"));
        assert!(hits[1].contains("source-rust/foo.rs:5"));
    }

    fn unique_scratch_dir(prefix: &str) -> std::path::PathBuf {
        static NEXT_SCRATCH: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let sequence = NEXT_SCRATCH.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        std::env::temp_dir().join(format!(
            "{prefix}-{}-{}-{sequence}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ))
    }

    #[test]
    fn unsafe_scanner_resists_char_literal_comment_and_test_brace_bypasses() {
        let scratch = unique_scratch_dir("omega-audit-unsafe");
        let source_path = scratch.join("source-rust/bar.rs");
        fs::create_dir_all(source_path.parent().unwrap()).unwrap();
        let source = concat!(
            "let quote = '\"'; unsafe { 1 };\n",
            "/* \" */ unsafe fn after_comment() {}\n",
            "/* unsafe */ let raw_c = cr#\"unsafe\"#;\n",
            "#[cfg(test)]\n",
            "mod tests {\n",
            "    const OPEN: &str = \"{\";\n",
            "    const CLOSE: char = '}';\n",
            "    unsafe fn test_only() {}\n",
            "}\n",
            "unsafe fn prod_after_test_mod() {}\n",
        );
        fs::write(&source_path, source).unwrap();

        let diff = concat!(
            "diff --git a/source-rust/bar.rs b/source-rust/bar.rs\n",
            "--- a/source-rust/bar.rs\n",
            "+++ b/source-rust/bar.rs\n",
            "@@ -0,0 +1,10 @@\n",
            "+let quote = '\"'; unsafe { 1 };\n",
            "+/* \" */ unsafe fn after_comment() {}\n",
            "+/* unsafe */ let raw_c = cr#\"unsafe\"#;\n",
            "+#[cfg(test)]\n",
            "+mod tests {\n",
            "+    const OPEN: &str = \"{\";\n",
            "+    const CLOSE: char = '}';\n",
            "+    unsafe fn test_only() {}\n",
            "+}\n",
            "+unsafe fn prod_after_test_mod() {}\n",
        );

        let hits = scan_added_unsafe(Some(&scratch), diff);
        let _ = fs::remove_dir_all(&scratch);

        assert_eq!(hits.len(), 3, "{hits:?}");
        assert!(hits[0].contains("source-rust/bar.rs:1"));
        assert!(hits[1].contains("source-rust/bar.rs:2"));
        assert!(hits[2].contains("source-rust/bar.rs:10"));
    }

    #[test]
    fn audit_diff_detects_stale_upstream_file_overlap_in_scratch_git_repo() {
        let scratch = unique_scratch_dir("omega-audit-diff");
        fs::create_dir_all(&scratch).unwrap();
        let run_git = |args: &[&str]| {
            let status = Command::new("git")
                .arg("-C")
                .arg(&scratch)
                .args(args)
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()
                .unwrap();
            assert!(status.success(), "git {args:?} failed");
        };
        run_git(&["init", "-b", "main"]);
        run_git(&["config", "user.name", "Test"]);
        run_git(&["config", "user.email", "test@example.com"]);
        fs::create_dir_all(scratch.join("source-rust")).unwrap();
        fs::write(scratch.join("source-rust/shared.rs"), "fn a() {}\n").unwrap();
        run_git(&["add", "."]);
        run_git(&["commit", "-m", "base"]);

        run_git(&["checkout", "-b", "topic"]);
        fs::write(
            scratch.join("source-rust/shared.rs"),
            "fn a() {}\nunsafe fn b() {}\n",
        )
        .unwrap();
        run_git(&["add", "."]);
        run_git(&["commit", "-m", "topic change"]);

        run_git(&["checkout", "main"]);
        fs::write(
            scratch.join("source-rust/shared.rs"),
            "fn a() { /* main moved */ }\n",
        )
        .unwrap();
        run_git(&["add", "."]);
        run_git(&["commit", "-m", "main moved"]);

        run_git(&["checkout", "topic"]);

        let packet = build_packet(
            &scratch,
            &AuditArgs {
                base: Some("main".to_owned()),
                target: "main".to_owned(),
                out: None,
                max_diff_lines: 200,
                no_diff: false,
                skip_gates: true,
            },
        )
        .unwrap();
        let _ = fs::remove_dir_all(&scratch);

        assert!(packet.contains("STALE / COLLISION RISK"), "{packet}");
        assert!(packet.contains("- `source-rust/shared.rs`"), "{packet}");
        assert!(
            packet.contains("Production `unsafe` additions | 1"),
            "{packet}"
        );
        assert!(packet.contains("+unsafe fn b() {}"), "{packet}");
    }
}
