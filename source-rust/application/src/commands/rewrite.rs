// Support submodule for `commands`: runs `omega source rewrite` — analyzes rewrite findings, plans token-exact edits, re-checks staged sources in memory, and reports (`--check`) or commits atomically.

use crate::arguments::RewriteSourceArguments;
use crate::diagnostic_output::DiagnosticOutput;
use artifacts::compile_timings::CompileTimings;
use compiler::{
    CompilerRequestOutcome, RewriteSourceId, SourceRewriteFindingKind, SourceRewriteQuery,
    StagedSourceOverride,
};
use diagnostics::Diagnostic;
use omega_source::{
    FileRewriteCommit, PlannedEdit, RewriteCandidate, RewriteRule, RewriteTarget, apply_edits,
    commit_file_edits, pending_recovery_journal, plan_file_edits,
};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use target::TargetProfile;

// Exit status for analysis, recheck, conflict, journal, or I/O failures —
// kept strictly distinct from exit `1` (CI `--check` edits-available status)
// and exit `2` (invalid CLI usage).
const REWRITE_FAILURE_EXIT: i32 = 200;

pub(crate) fn run(arguments: RewriteSourceArguments, output: DiagnosticOutput) {
    let exit_code = execute(arguments, output);
    if exit_code != 0 {
        std::process::exit(exit_code);
    }
}

fn execute(arguments: RewriteSourceArguments, output: DiagnosticOutput) -> i32 {
    let root_path = arguments.root_path.clone();
    let writable_root = root_path
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
        .to_path_buf();

    // Refuse to start a new mutating rewrite while a prior recovery journal is
    // still present, so an interrupted transaction is never overwritten.
    if !arguments.check
        && let Some(journal) = pending_recovery_journal(&writable_root)
    {
        eprintln!(
            "unfinished rewrite recovery journal exists at {}; recover or roll back before running another rewrite",
            journal.display()
        );
        return REWRITE_FAILURE_EXIT;
    }

    let profile = match TargetProfile::from_omega_target_name(arguments.target_name.as_deref()) {
        Ok(profile) => profile,
        Err(diagnostic) => return report_compiler_failure(&[diagnostic], output),
    };

    let scratch =
        match platform_custody::temporary_directory::TemporaryDirectory::create("rewrite", false) {
            Ok(dir) => dir,
            Err(error) => {
                eprintln!("cannot prepare rewrite scratch directory: {error}");
                return REWRITE_FAILURE_EXIT;
            }
        };

    let products = match package_manager::project::open_products(
        package_manager::project::ProjectInput::File(&root_path),
        &[profile],
        false,
        false,
        scratch.path(),
        package_manager::project::RootBuildInputs::default(),
    ) {
        Ok(products) => products,
        Err(diagnostics) => return report_compiler_failure(&diagnostics, output),
    };

    let planned = match products.select(profile) {
        Ok(planned) => planned,
        Err(diagnostics) => return report_compiler_failure(&diagnostics, output),
    };

    let stage = match planned.product_stage(&[profile]) {
        Ok(stage) => stage,
        Err(diagnostics) => return report_compiler_failure(&diagnostics, output),
    };

    let query = build_query(&arguments.rules);
    let mut timings = CompileTimings::default();
    let analysis = match stage.analyze_source_rewrites(query, &writable_root, &mut timings) {
        Ok(analysis) => analysis,
        Err(mut diagnostics) => {
            planned.attribute_diagnostics(&mut diagnostics);
            return report_compiler_failure(&diagnostics, output);
        }
    };

    if analysis.findings.is_empty() {
        return 0;
    }

    // Group findings per writable file (`SourceId`) using flat sorted arrays
    // instead of `BTreeMap` node allocations.
    let mut snapshots = analysis.snapshots;
    snapshots.sort_unstable_by_key(|snap| snap.source_id.0);

    let mut findings = analysis.findings;
    findings.sort_by_key(|finding| finding.source_id.0);

    let mut planned_files: Vec<(RewriteSourceId, PathBuf, Arc<str>, String, Vec<PlannedEdit>)> =
        Vec::new();
    let mut candidates: Vec<RewriteCandidate> = Vec::new();
    let mut snapshot_cursor = 0usize;
    let mut iter = findings.into_iter().peekable();
    while let Some(first) = iter.next() {
        let source_id_raw = first.source_id.0;
        let Some(snap_idx) =
            find_by_usize_key_from(&snapshots, snapshot_cursor, source_id_raw, |snap| {
                snap.source_id.0
            })
        else {
            eprintln!("internal rewrite error: missing source snapshot for finding");
            return REWRITE_FAILURE_EXIT;
        };
        snapshot_cursor = snap_idx + 1;
        let snap = &snapshots[snap_idx];
        candidates.clear();
        let (rule, target) = convert_finding(first.kind);
        candidates.push(RewriteCandidate {
            rule,
            target,
            description: first.description,
        });
        while let Some(finding) = iter.next_if(|next| next.source_id.0 == source_id_raw) {
            let (rule, target) = convert_finding(finding.kind);
            candidates.push(RewriteCandidate {
                rule,
                target,
                description: finding.description,
            });
        }
        let edits = match plan_file_edits(&snap.source, &candidates) {
            Ok(edits) => edits,
            Err(error) => {
                eprintln!("{}: {error}", snap.path.display());
                return REWRITE_FAILURE_EXIT;
            }
        };
        if edits.is_empty() {
            continue;
        }
        let updated = match apply_edits(&snap.source, &edits) {
            Ok(updated) => updated,
            Err(error) => {
                eprintln!("{}: {error}", snap.path.display());
                return REWRITE_FAILURE_EXIT;
            }
        };
        if updated == snap.source.as_ref() {
            continue;
        }
        planned_files.push((
            snap.source_id,
            snap.path.clone(),
            Arc::clone(&snap.source),
            updated,
            edits,
        ));
    }

    if planned_files.is_empty() {
        return 0;
    }

    // Mandatory staged recheck: compile and check the full edited source set
    // in memory before reporting or modifying any file on disk.
    let overrides: Vec<StagedSourceOverride> = planned_files
        .iter()
        .map(|(id, _, _, updated, edits)| StagedSourceOverride {
            source_id: *id,
            updated_source: Arc::<str>::from(updated.as_str()),
            edit_deltas: edits
                .iter()
                .map(|e| (e.span.start, e.span.end, e.replacement.len()))
                .collect(),
        })
        .collect();
    if let Err(mut diagnostics) = stage.recheck_staged_source_rewrites(&overrides, &mut timings) {
        planned.attribute_diagnostics(&mut diagnostics);
        eprintln!("staged rewrite recheck failed; no files were modified");
        return report_compiler_failure(&diagnostics, output);
    }

    if arguments.check {
        for (_, path, _, _, edits) in &planned_files {
            for edit in edits {
                println!(
                    "{}:{}:{}: {}: {}",
                    path.display(),
                    edit.line,
                    edit.column,
                    edit.rule,
                    edit.description
                );
            }
        }
        return 1;
    }

    let commits: Vec<FileRewriteCommit> = planned_files
        .iter()
        .map(|(_, path, original, updated, _)| FileRewriteCommit {
            path: path.clone(),
            original_bytes: original.as_bytes().to_vec(),
            updated_text: updated.clone(),
        })
        .collect();
    if let Err(error) = commit_file_edits(&writable_root, &commits) {
        eprintln!("{error}");
        return REWRITE_FAILURE_EXIT;
    }

    for (_, path, _, _, edits) in &planned_files {
        for edit in edits {
            println!(
                "{}:{}:{}: {}: {}",
                path.display(),
                edit.line,
                edit.column,
                edit.rule,
                edit.description
            );
        }
    }
    0
}

fn build_query(rules: &[RewriteRule]) -> SourceRewriteQuery {
    let mut query = SourceRewriteQuery::default();
    for &rule in rules {
        match rule {
            RewriteRule::RedundantCallMarkers => query.redundant_call_markers = true,
            RewriteRule::RedundantTerminates => query.redundant_terminates = true,
            RewriteRule::RedundantEffectClauses => query.redundant_effect_clauses = true,
            RewriteRule::RedundantInvokes => query.redundant_invokes = true,
        }
    }
    query
}

fn convert_finding(kind: SourceRewriteFindingKind) -> (RewriteRule, RewriteTarget) {
    match kind {
        SourceRewriteFindingKind::CallMarker {
            call_span,
            strip_suspend,
            strip_block,
        } => (
            RewriteRule::RedundantCallMarkers,
            RewriteTarget::CallMarker {
                call_span,
                strip_suspend,
                strip_block,
            },
        ),
        SourceRewriteFindingKind::MachineTerminatesOptOut { machine_span } => (
            RewriteRule::RedundantTerminates,
            RewriteTarget::MachineTerminatesOptOut { machine_span },
        ),
        SourceRewriteFindingKind::MachineSuspendsOptOut { keyword_span } => (
            RewriteRule::RedundantEffectClauses,
            RewriteTarget::MachineSuspendsOptOut { keyword_span },
        ),
        SourceRewriteFindingKind::MachineBlocksOptOut { keyword_span } => (
            RewriteRule::RedundantEffectClauses,
            RewriteTarget::MachineBlocksOptOut { keyword_span },
        ),
        SourceRewriteFindingKind::MachineCrashesOptOut { keyword_span } => (
            RewriteRule::RedundantEffectClauses,
            RewriteTarget::MachineCrashesOptOut { keyword_span },
        ),
        SourceRewriteFindingKind::MachineInvokesClause { clause_span } => (
            RewriteRule::RedundantInvokes,
            RewriteTarget::MachineInvokesClause { clause_span },
        ),
    }
}

fn report_compiler_failure(diagnostics: &[Diagnostic], output: DiagnosticOutput) -> i32 {
    eprintln!("{}", output.diagnostics(diagnostics));
    let outcome = CompilerRequestOutcome::of_refusal(diagnostics);
    let code = i32::from(outcome.halt_value());
    if code <= 2 {
        REWRITE_FAILURE_EXIT
    } else {
        code
    }
}

// Advance linearly through `snapshots` sorted by `source_id`, checking the
// first and last elements before falling back to binary search on the middle.
fn find_by_usize_key_from<T>(
    items: &[T],
    start: usize,
    target: usize,
    key: impl Fn(&T) -> usize,
) -> Option<usize> {
    let tail = items.get(start..)?;
    let (first, rest) = tail.split_first()?;
    match key(first).cmp(&target) {
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Equal => return Some(start),
        std::cmp::Ordering::Less => {}
    }
    let (last, middle) = rest.split_last()?;
    match key(last).cmp(&target) {
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Equal => return Some(items.len() - 1),
        std::cmp::Ordering::Greater => {}
    }
    middle
        .binary_search_by_key(&target, key)
        .ok()
        .map(|offset| start + 1 + offset)
}
