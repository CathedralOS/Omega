/*
Repository admission rules (`cargo xtask check-rules`).

This module is the entry point for static repository checks. When `run` executes
without an update flag, we:
  1. Harvest the `semantic_id!` catalog once (`semantic_id_names`) so dense-ID
     map checks know every dense identifier type in the workspace.
  2. Scan every `.rs` and contract `.md` file once in parallel
     (`compute_all_ratchet_counts`) to produce all seven count ratchets
     (`source_text_reads.txt`, `contract_status_phrases.txt`,
     `dense_id_maps.txt`, `cache_state.txt`, `place_transport.txt`,
     `clause_term_readers.txt`, `workspace_crate_count.txt`) alongside the
     checking interior-state scan.
  3. Check the self-host Omega compiler subset (`bootstrap/omega/SUBSET.md`)
     and dangling task-ID citations (`tools/ratchets/dangling_task_ids.txt`).
  4. Resolve a single PR merge base (`pr_diff_base`) before inspecting git
     diffs, verify that edited ratchet and dangling-task baselines only stayed
     flat or moved down (preserving ceilings across `git diff -M` renames), and
     run diff hygiene, measurement-file limits, and the Rust anti-cheat scan on
     newly added `+` lines.
  5. Validate `TASKS.md` discrete line shape, and when `--title` / `--body-file`
     are supplied, validate the commit lane (`AGENTS.md`), `Agent:` provenance,
     and compiler-lane `Gate:` / `Proof:` / `Spec:` trailers.

Passing any ratchet `--update-*` flag or `--update-dangling-task-ids` rewrites
the corresponding baseline file(s) and exits before running the diff checks.
*/

/*
Scope boundary: `check-rules` only enforces static text/diff invariants, count
ratchets, and PR metadata. It never invokes `rustc`, `omega`, or `rustfmt` —
crate-graph dependency rules belong to `check-boundary`, formatting belongs to
`fmt`, and behavioral proof belongs to the compiler and test suites.
*/

/*
Unit and scratch-git integration tests live in `rules/tests.rs`, including a
live workspace check that verifies all checked-in baselines match current counts
and that the single-pass parallel scan matches each per-ratchet scan.
*/

mod board_and_tasks;
mod bootstrap_subset;
mod commit_metadata;
mod diff_hygiene;
mod ratchets;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::repo_root;
use crate::repository::git;

use self::board_and_tasks::{
    DANGLING_BASELINE, TASK_BOARDS, TASKS_BOARD, board_task_ids, citing_documents,
    dangling_task_ids, dangling_task_violations, read_dangling_baseline, tasks_board_violations,
};
use self::bootstrap_subset::bootstrap_subset_violations;
use self::commit_metadata::{
    gate_violations, lanes, proof_violations, provenance_violations, spec_violations,
    subject_violations,
};
pub(crate) use self::diff_hygiene::strip_line_comments_and_strings;
use self::diff_hygiene::{
    diff_anticheat_violations, diff_hygiene_violations, measurement_violations,
};
use self::ratchets::{
    RATCHET_SPECS, compute_all_ratchet_counts, compute_ratchet_counts, format_ratchet_file,
    ratchet_baseline_increase_violations, ratchet_violations, read_baseline, semantic_id_names,
};
pub(crate) use self::ratchets::{is_product_rel_path, test_module_line_ranges};

const COMPILER_GUIDE: &str = "source-rust/subsystems/compiler/README.md";

pub(super) const FACTS_ROOT: &str = "samples/spec/";

pub(super) fn show_git_file(root: &Path, rev: &str, path: &str) -> Result<String, String> {
    git(root, &["show", &format!("{rev}:{path}")])
}

pub(crate) fn pr_diff_base(root: &Path, requested: Option<&str>) -> Result<String, String> {
    // Every diff rule must inspect the topic's changes, not undo work that
    // arrived on its target after the fork. Resolve once so concurrent fetches
    // cannot make the diff checks use different bases.
    let requested = requested.unwrap_or("origin/main");
    let bases = git(root, &["merge-base", "--all", requested, "HEAD"])?;
    let bases: Vec<_> = bases.lines().filter(|base| !base.is_empty()).collect();
    match bases.as_slice() {
        [base] => Ok((*base).to_owned()),
        _ => Err(format!(
            "expected one PR merge base for {requested} and HEAD, found {}; fetch the needed history or name an ancestor commit with --base",
            bases.len()
        )),
    }
}

fn changed_paths(root: &Path, base: &str) -> Result<Vec<(char, String)>, String> {
    let diff = git(
        root,
        &["diff", "--name-status", "--no-renames", base, "HEAD"],
    )?;
    let mut changes = Vec::new();
    for line in diff.lines() {
        let (status, path) = line
            .split_once('\t')
            .ok_or_else(|| format!("invalid git diff entry: {line}"))?;
        let status = status.chars().next().ok_or("missing git diff status")?;
        changes.push((status, path.to_owned()));
    }
    Ok(changes)
}

/// Map `new_path -> old_path` for files renamed between `base` and `HEAD`.
pub(super) fn renamed_paths(root: &Path, base: &str) -> Result<BTreeMap<String, String>, String> {
    let diff = git(root, &["diff", "--name-status", "-M", base, "HEAD"])?;
    let mut renames = BTreeMap::new();
    for line in diff.lines() {
        let mut fields = line.split('\t');
        let Some(status) = fields.next() else {
            continue;
        };
        if status.starts_with('R')
            && let (Some(old_path), Some(new_path)) = (fields.next(), fields.next())
        {
            renames.insert(new_path.to_owned(), old_path.to_owned());
        }
    }
    Ok(renames)
}

pub(crate) fn rust_unified_diff(root: &Path, base: &str) -> Result<String, String> {
    git(
        root,
        &["diff", "-U0", "--no-color", base, "HEAD", "--", "*.rs"],
    )
}

pub(crate) fn scan_rust_anticheat(root: &Path, base: &str) -> Result<Vec<String>, String> {
    let unified = rust_unified_diff(root, base)?;
    Ok(diff_anticheat_violations(Some(root), &unified))
}

pub(super) fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

// --- File walking helpers ---

pub(super) fn collect_files_with_ext(
    dir: &Path,
    root: &Path,
    ext: &str,
    out: &mut Vec<PathBuf>,
) -> Result<(), String> {
    let read_error = |error| {
        format!(
            "{}: cannot read directory: {error}",
            dir.strip_prefix(root).unwrap_or(dir).display()
        )
    };
    let mut paths = fs::read_dir(dir)
        .map_err(read_error)?
        .map(|entry| entry.map(|entry| entry.path()))
        .collect::<Result<Vec<_>, _>>()
        .map_err(read_error)?;
    paths.sort();
    for path in paths {
        // Omega packages such as psi-to-code/targets/target contain authored source.
        if ext != "omg" && path.file_name().is_some_and(|name| name == "target") {
            continue;
        }
        if path.is_dir() {
            collect_files_with_ext(&path, root, ext, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some(ext) {
            out.push(path);
        }
    }
    Ok(())
}

fn report_error(error: String) -> u8 {
    eprintln!("check_rules: {error}");
    1
}

fn read_rule_file(root: &Path, file: &str) -> Result<String, u8> {
    fs::read_to_string(root.join(file)).map_err(|error| report_error(format!("{file}: {error}")))
}

fn write_baseline(root: &Path, file: &str, contents: &str) -> Result<(), u8> {
    fs::write(root.join(file), contents)
        .map_err(|error| report_error(format!("{file}: cannot write baseline: {error}")))
}

pub fn run(args: &[String]) -> Result<(), u8> {
    let mut base: Option<String> = None;
    let mut title: Option<String> = None;
    let mut body_file: Option<PathBuf> = None;
    let mut update_flags = BTreeSet::new();
    let mut update_dangling = false;

    let mut argument_index = 0;
    while argument_index < args.len() {
        match args[argument_index].as_str() {
            "--base" => {
                argument_index += 1;
                base = args.get(argument_index).cloned();
            }
            "--title" => {
                argument_index += 1;
                title = args.get(argument_index).cloned();
            }
            "--body-file" => {
                argument_index += 1;
                body_file = args.get(argument_index).map(PathBuf::from);
            }
            "--update-dangling-task-ids" => {
                update_dangling = true;
            }
            "-h" | "--help" => {
                println!(
                    "usage: cargo xtask check-rules [--base <rev>] [--title <title>] [--body-file <path>]"
                );
                return Ok(());
            }
            other => {
                let flag = other.strip_prefix("--").unwrap_or("");
                if RATCHET_SPECS
                    .iter()
                    .any(|ratchet_spec| ratchet_spec.flag == flag)
                {
                    update_flags.insert(flag.to_owned());
                } else {
                    eprintln!("check-rules: unknown argument `{other}`");
                    return Err(2);
                }
            }
        }
        argument_index += 1;
    }

    let root = repo_root()?;
    let semantic_ids = semantic_id_names(&root).map_err(report_error)?;

    if !update_flags.is_empty() {
        for (ratchet_index, spec) in RATCHET_SPECS.iter().enumerate() {
            if update_flags.contains(spec.flag) {
                let counts = compute_ratchet_counts(&root, ratchet_index, &semantic_ids)
                    .map_err(report_error)?;
                let text = format_ratchet_file(spec, &counts);
                write_baseline(&root, spec.baseline, &text)?;
                println!(
                    "check_rules: wrote {} files to {}",
                    counts.len(),
                    spec.baseline
                );
            }
        }
        return Ok(());
    }

    let boards: Vec<String> = TASK_BOARDS
        .iter()
        .map(|board| read_rule_file(&root, board))
        .collect::<Result<_, _>>()?;
    let dangling = dangling_task_ids(
        &citing_documents(&root).map_err(report_error)?,
        &board_task_ids(&boards),
    );
    if update_dangling {
        let mut lines = vec![
            "# Task IDs cited by samples/cli/facts READMEs that no board holds.".to_owned(),
            "# Written by `cargo xtask check-rules --update-dangling-task-ids`.".to_owned(),
            "# Entries may only be removed: repoint a citation to its current board".to_owned(),
            "# item, or delete it when the work is done.".to_owned(),
        ];
        for (path, task) in &dangling {
            if path.starts_with(FACTS_ROOT) {
                lines.push(format!("{path} {task}"));
            }
        }
        let text = lines.join("\n") + "\n";
        write_baseline(&root, DANGLING_BASELINE, &text)?;
        println!(
            "check_rules: wrote {} citations to {DANGLING_BASELINE}",
            read_dangling_baseline(&text).len()
        );
        return Ok(());
    }

    let mut violations = Vec::new();
    let (all_counts, interior_violations) =
        compute_all_ratchet_counts(&root, &semantic_ids).map_err(report_error)?;
    for (ratchet_index, spec) in RATCHET_SPECS.iter().enumerate() {
        let baseline_text = read_rule_file(&root, spec.baseline)?;
        let baseline = read_baseline(&baseline_text);
        violations.extend(ratchet_violations(
            spec,
            &all_counts[ratchet_index],
            &baseline,
        ));
    }

    violations.extend(interior_violations);
    violations.extend(bootstrap_subset_violations(&root));

    let dangling_baseline_text = read_rule_file(&root, DANGLING_BASELINE)?;
    violations.extend(dangling_task_violations(
        &dangling,
        &read_dangling_baseline(&dangling_baseline_text),
    ));

    let base_rev = pr_diff_base(&root, base.as_deref()).map_err(|error| {
        eprintln!("check_rules: {error}");
        2u8
    })?;

    let changes = changed_paths(&root, &base_rev).map_err(report_error)?;
    let renames = renamed_paths(&root, &base_rev).map_err(report_error)?;
    let changed_set: BTreeSet<&str> = changes.iter().map(|(_, p)| p.as_str()).collect();
    for spec in RATCHET_SPECS {
        if changed_set.contains(spec.baseline)
            && let Ok(base_text) = show_git_file(&root, &base_rev, spec.baseline)
        {
            let head_text = read_rule_file(&root, spec.baseline)?;
            violations.extend(ratchet_baseline_increase_violations(
                spec,
                &read_baseline(&base_text),
                &read_baseline(&head_text),
                &renames,
            ));
        }
    }
    if changed_set.contains(DANGLING_BASELINE)
        && let Ok(base_text) = show_git_file(&root, &base_rev, DANGLING_BASELINE)
    {
        let base_entries = read_dangling_baseline(&base_text);
        let head_entries = read_dangling_baseline(&dangling_baseline_text);
        for (path, task) in &head_entries {
            let existed = base_entries.contains(&(path.clone(), task.clone()))
                || renames
                    .get(path)
                    .is_some_and(|old| base_entries.contains(&(old.clone(), task.clone())));
            if !existed {
                violations.push(format!(
                    "{DANGLING_BASELINE}: added dangling task citation `{path} {task}` relative to base; entries may only be removed"
                ));
            }
        }
    }

    violations.extend(diff_hygiene_violations(&changes));
    violations.extend(measurement_violations(&root, &changes));
    let rust_diff = rust_unified_diff(&root, &base_rev).map_err(report_error)?;
    violations.extend(diff_anticheat_violations(Some(&root), &rust_diff));

    let head_tasks = fs::read_to_string(root.join(TASKS_BOARD))
        .or_else(|_| show_git_file(&root, "HEAD", TASKS_BOARD))
        .map_err(report_error)?;
    violations.extend(tasks_board_violations(&head_tasks));

    if let Some(pr_title) = &title {
        let agents_text = fs::read_to_string(root.join("AGENTS.md")).unwrap_or_default();
        violations.extend(subject_violations(pr_title, &lanes(&agents_text)));
    }
    if let Some(body_path) = body_file {
        let body = fs::read_to_string(&body_path).unwrap_or_default();
        violations.extend(provenance_violations(&body));
        if let Some(pr_title) = &title {
            violations.extend(gate_violations(pr_title, &body));
            violations.extend(proof_violations(pr_title, &body));
            violations.extend(spec_violations(pr_title, &body, &root));
        }
    }

    for violation in &violations {
        eprintln!("check_rules: {violation}");
    }
    if violations.is_empty() {
        let short_base = &base_rev[..base_rev.len().min(12)];
        println!("check_rules: clean against {short_base}");
        Ok(())
    } else {
        Err(1)
    }
}
