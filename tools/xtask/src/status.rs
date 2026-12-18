/*
Packs unfiltered `sample-gate` JSON reports into the public `/status/`
snapshot (`mbx xtask status-pack --out <status.json>`).

We discover the repository's sample inventory under `samples/`, validate
`wiki/status/features.json` against existing spec files and live `TASKS.md`
entries, and fold each supplied `--sample-gate` report (hashed with SHA-256)
into per-host `OutcomeCounts`, `samples/<group>/<sub...>` category rollups,
the top 20 normalized failure clusters per host, the `FLAGSHIP_PROGRAMS`
matrix, and the six release-gate rows (`RC-REPOSITORY` through
`RC-REPRESENTATIVE-PROGRAMS`). All reports must share one commit SHA and
distinct targets; dirty worktree reports are rejected unless `--allow-dirty`
is passed (and still recorded as `dirty: true`).
*/

/*
Gate closure rule: a host can mark `RC-NATIVE-MATRIX`, `RC-DIAGNOSTICS`, or
`RC-REPRESENTATIVE-PROGRAMS` as `"pass"` only when its report was a clean,
unfiltered `GateMode::Full` run whose sample set matches the clean repository
inventory at that exact commit (`RepoInventory::covers`). Partial, filtered,
check-only, source-only, or dirty runs stay `"open"` / `"partial"`.
*/

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::repository::git;
use crate::samples::summary::diagnostic;
use crate::samples::{GateMode, discover_samples};
use crate::{execution, repo_root};

const SCHEMA_VERSION: u32 = 1;

/// The six hosted targets Omega must ship on (`rust_compiler_completion.md`).
const HOSTED_TARGETS: &[&str] = &[
    "linux_x86_64",
    "linux_arm64",
    "macos_arm64",
    "macos_x86_64",
    "windows_x86_64",
    "windows_arm64",
];

/// End-to-end flagship programs surfaced explicitly on `/status/`.
const FLAGSHIP_PROGRAMS: &[(&str, &str, &str)] = &[
    (
        "window_demo",
        "samples/programs/gui/window_demo",
        "Native GUI window blitting 60 frames",
    ),
    (
        "Hollow",
        "samples/programs/gui/dungeon_crawler",
        "Interactive dungeon-crawler engine",
    ),
    (
        "windowed_calculator",
        "samples/programs/gui/windowed_calculator",
        "Desktop GUI calculator",
    ),
    (
        "image_viewer",
        "samples/programs/gui/image_viewer",
        "Native image viewer",
    ),
    (
        "uefi_hello",
        "samples/programs/uefi/uefi_hello",
        "Freestanding UEFI entry",
    ),
    (
        "squalr",
        "samples/apps/squalr",
        "Multi-module application sample",
    ),
];

#[derive(Debug, Deserialize)]
struct SampleGateReport {
    commit: String,
    #[serde(default)]
    dirty_inputs_sha256: Option<String>,
    target: String,
    mode: String,
    #[serde(default)]
    filtered: bool,
    samples: Vec<SampleRow>,
}

#[derive(Debug, Deserialize)]
struct SampleRow {
    sample: String,
    result: String,
    #[serde(default)]
    detail: String,
}

#[derive(Debug, Clone, Default, Serialize, PartialEq, Eq)]
struct OutcomeCounts {
    total: usize,
    pass: usize,
    rejected: usize,
    incomplete: usize,
    checked: usize,
    no_oracle: usize,
    not_host_runnable: usize,
    fail: usize,
}

impl OutcomeCounts {
    fn record(&mut self, result: &str) {
        self.total += 1;
        match result {
            "pass" => self.pass += 1,
            "rejected" | "native-rejected" => self.rejected += 1,
            "incomplete" => self.incomplete += 1,
            "checked" | "reviewed" => self.checked += 1,
            "no-oracle" => self.no_oracle += 1,
            "not-host-runnable" => self.not_host_runnable += 1,
            _ => self.fail += 1,
        }
    }
}

#[derive(Debug, Serialize)]
struct HostStatus {
    target: String,
    status: String,                // `"pass"`, `"partial"`, or `"not_run"`.
    mode: Option<String>,          // `GateMode::name()` from the report, or `None` if unrun.
    dirty: bool, // True when the report carried a non-empty `dirty_inputs_sha256`.
    report_sha256: Option<String>, // SHA-256 of the raw `sample-gate` JSON file.
    counts: OutcomeCounts,
}

#[derive(Debug, Serialize)]
struct CategoryRow {
    category: String,
    group: String,
    counts: OutcomeCounts,
}

#[derive(Debug, Serialize)]
struct HostCategories {
    target: String,
    categories: Vec<CategoryRow>,
}

#[derive(Debug, Serialize)]
struct FailureCluster {
    target: String,
    count: usize,
    diagnostic: String,
    example: String,
}

#[derive(Debug, Serialize)]
struct FlagshipRow {
    name: String,
    path: String,
    description: String,
    results: BTreeMap<String, String>,
}

#[derive(Debug, Serialize)]
struct GateRow {
    id: String,
    label: String,
    subtitle: String,
    targets: BTreeMap<String, String>,
    note: String,
}

#[derive(Debug, Serialize)]
struct RepoInventory {
    #[serde(skip)]
    paths: BTreeSet<String>, // Relative `samples/...` paths discovered in this checkout.
    #[serde(skip)]
    clean_revision: Option<String>, // `HEAD` SHA when `samples/` has no uncommitted changes.
    total_samples: usize,
    groups: BTreeMap<String, usize>,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
struct FeatureRow {
    area: String,
    name: String,
    rust_status: String,
    omega_status: String,
    spec: String,
    #[serde(default)]
    task: Option<String>,
    summary: String,
}

#[derive(Debug, Serialize)]
struct StatusSnapshot {
    schema_version: u32,
    commit: String,
    profile: String,
    release_url: Option<String>,
    inventory: RepoInventory,
    features: Vec<FeatureRow>,
    hosts: Vec<HostStatus>,
    gates: Vec<GateRow>,
    categories_by_host: Vec<HostCategories>,
    failure_clusters: Vec<FailureCluster>,
    flagship_programs: Vec<FlagshipRow>,
    benchmarks: Option<serde_json::Value>,
}

struct Options {
    output_path: PathBuf,
    sample_gates: Vec<PathBuf>,
    profile: String,
    commit: Option<String>,
    release_url: Option<String>,
    allow_dirty: bool,
    repo_checks_passed: bool,
}

fn usage() -> &'static str {
    "\
usage: cargo xtask status-pack --out <status.json> [options]

options:
  --out <path>                 Output path for the packed status.json (required)
  --sample-gate <path>         Unfiltered sample-gate JSON report (repeatable, one per host target)
  --profile <release|dev>      Compiler build profile used for the run (default: dev)
  --commit <sha>               Explicit commit SHA (only needed when no --sample-gate is supplied)
  --release-url <url>          Pinned GitHub Release URL holding the raw evidence bundle
  --allow-dirty                Allow reports with dirty_inputs_sha256 (still recorded as dirty: true)
  --repo-checks-passed         Mark RC-REPOSITORY pass when fmt, clippy, check, and boundary passed"
}

fn parse_args(args: &[String]) -> Result<Options, String> {
    let mut output_path = None;
    let mut sample_gates = Vec::new();
    let mut profile = "dev".to_owned();
    let mut commit = None;
    let mut release_url = None;
    let mut allow_dirty = false;
    let mut repo_checks_passed = false;

    let mut argument_index = 0;
    while argument_index < args.len() {
        match args[argument_index].as_str() {
            "-h" | "--help" => return Err(usage().to_owned()),
            "--out" => {
                argument_index += 1;
                output_path = Some(PathBuf::from(
                    args.get(argument_index).ok_or("--out requires a path")?,
                ));
            }
            "--sample-gate" => {
                argument_index += 1;
                sample_gates.push(PathBuf::from(
                    args.get(argument_index)
                        .ok_or("--sample-gate requires a path")?,
                ));
            }
            "--profile" => {
                argument_index += 1;
                let value = args
                    .get(argument_index)
                    .ok_or("--profile requires `release` or `dev`")?;
                if !matches!(value.as_str(), "release" | "dev") {
                    return Err(format!(
                        "--profile must be `release` or `dev`, got `{value}`"
                    ));
                }
                profile = value.clone();
            }
            "--commit" => {
                argument_index += 1;
                commit = Some(
                    args.get(argument_index)
                        .ok_or("--commit requires a revision SHA")?
                        .clone(),
                );
            }
            "--release-url" => {
                argument_index += 1;
                release_url = Some(
                    args.get(argument_index)
                        .ok_or("--release-url requires a URL")?
                        .clone(),
                );
            }
            "--allow-dirty" => allow_dirty = true,
            "--repo-checks-passed" => repo_checks_passed = true,
            other => return Err(format!("unknown option `{other}`\n\n{}", usage())),
        }
        argument_index += 1;
    }

    let output_path = output_path.ok_or_else(|| format!("--out is required\n\n{}", usage()))?;
    Ok(Options {
        output_path,
        sample_gates,
        profile,
        commit,
        release_url,
        allow_dirty,
        repo_checks_passed,
    })
}

fn sample_category(rel_path: &str) -> (String, String) {
    let trimmed = rel_path.strip_prefix("samples/").unwrap_or(rel_path);
    let mut parts = trimmed.split('/');
    let group = parts.next().unwrap_or("other").to_owned();
    let sub = parts.next().unwrap_or(&group);
    (group.clone(), format!("{group}/{sub}"))
}

fn scan_repo_inventory(root: &Path, head: &str) -> Result<RepoInventory, String> {
    let projects = discover_samples(&root.join("samples"), root, &[], false)?;
    let mut groups = BTreeMap::new();
    let mut paths = BTreeSet::new();
    for project in projects {
        let (group, _) = sample_category(&project.rel_path);
        *groups.entry(group).or_default() += 1;
        paths.insert(project.rel_path);
    }
    let changes = git(
        root,
        &[
            "status",
            "--porcelain",
            "--untracked-files=normal",
            "--",
            "samples",
        ],
    )?;
    Ok(RepoInventory {
        total_samples: paths.len(),
        groups,
        paths,
        clean_revision: changes.is_empty().then(|| head.to_owned()),
    })
}

impl RepoInventory {
    fn covers(&self, report: &SampleGateReport) -> bool {
        if report.filtered
            || self.clean_revision.as_deref() != Some(report.commit.as_str())
            || self.paths.is_empty()
            || report.samples.len() != self.paths.len()
        {
            return false;
        }
        let reported: BTreeSet<_> = report
            .samples
            .iter()
            .map(|row| row.sample.as_str())
            .collect();
        reported
            .into_iter()
            .eq(self.paths.iter().map(String::as_str))
    }
}

fn load_and_validate_features(root: &Path) -> Result<Vec<FeatureRow>, String> {
    let features_path = root.join("wiki/status/features.json");
    let raw = fs::read_to_string(&features_path)
        .map_err(|e| format!("{}: {e}", features_path.display()))?;
    let features: Vec<FeatureRow> = serde_json::from_str(&raw)
        .map_err(|e| format!("{}: invalid JSON: {e}", features_path.display()))?;
    let tasks_md =
        fs::read_to_string(root.join("TASKS.md")).map_err(|e| format!("TASKS.md: {e}"))?;
    validate_features(&features, root, &tasks_md)?;
    Ok(features)
}

fn validate_features(features: &[FeatureRow], root: &Path, tasks_md: &str) -> Result<(), String> {
    for row in features {
        for (compiler, status) in [
            ("rust_status", row.rust_status.as_str()),
            ("omega_status", row.omega_status.as_str()),
        ] {
            if !matches!(status, "implemented" | "in_progress" | "planned") {
                return Err(format!(
                    "feature `{}` has invalid {compiler} `{status}` (expected implemented, in_progress, or planned)",
                    row.name
                ));
            }
        }
        if !root.join(&row.spec).is_file() {
            return Err(format!(
                "feature `{}` points to missing spec `{}`",
                row.name, row.spec
            ));
        }
        if let Some(ref task_id) = row.task {
            let needle = format!("**{task_id}.**");
            if !tasks_md.contains(&needle) {
                return Err(format!(
                    "feature `{}` references `{task_id}`, which is no longer in TASKS.md — update wiki/status/features.json",
                    row.name
                ));
            }
        }
    }
    Ok(())
}

fn pack_reports(
    reports: Vec<(SampleGateReport, String)>,
    inventory: RepoInventory,
    features: Vec<FeatureRow>,
    profile: String,
    explicit_commit: Option<String>,
    release_url: Option<String>,
    allow_dirty: bool,
    repo_checks_passed: bool,
) -> Result<StatusSnapshot, String> {
    let mut commit = explicit_commit;
    let mut seen_targets = BTreeSet::new();
    let mut host_map: BTreeMap<String, HostStatus> = BTreeMap::new();
    let mut categories_by_host = Vec::new();
    let mut failure_clusters = Vec::new();
    let mut flagship_results: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
    let mut full_gate_targets = BTreeSet::new();

    for (report, digest) in reports {
        if let Some(ref existing) = commit {
            if existing != &report.commit {
                return Err(format!(
                    "mismatched commits across reports: expected `{existing}`, got `{}` for `{}`",
                    report.commit, report.target
                ));
            }
        } else {
            commit = Some(report.commit.clone());
        }

        if !seen_targets.insert(report.target.clone()) {
            return Err(format!(
                "duplicate sample-gate report for target `{}`",
                report.target
            ));
        }

        let dirty = report
            .dirty_inputs_sha256
            .as_deref()
            .is_some_and(|s| !s.is_empty());
        if dirty && !allow_dirty {
            return Err(format!(
                "report for `{}` was recorded on a dirty worktree (pass --allow-dirty to include it explicitly)",
                report.target
            ));
        }

        let is_full = report.mode == GateMode::Full.name() && inventory.covers(&report);
        if is_full {
            full_gate_targets.insert(report.target.clone());
        }

        let mut counts = OutcomeCounts::default();
        let mut cat_map: BTreeMap<String, (String, OutcomeCounts)> = BTreeMap::new();
        let mut diag_groups: BTreeMap<String, (usize, String)> = BTreeMap::new();

        for row in &report.samples {
            counts.record(&row.result);
            let (group, category) = sample_category(&row.sample);
            let entry = cat_map
                .entry(category)
                .or_insert_with(|| (group, OutcomeCounts::default()));
            entry.1.record(&row.result);

            if row.result == "fail" {
                let key = diagnostic(&row.detail);
                let grp = diag_groups
                    .entry(key)
                    .or_insert_with(|| (0usize, row.sample.clone()));
                grp.0 += 1;
            }

            for &(_, prefix, _) in FLAGSHIP_PROGRAMS {
                if row.sample == prefix || row.sample.starts_with(&format!("{prefix}/")) {
                    let per_target = flagship_results.entry(prefix.to_owned()).or_default();
                    let current = per_target.get(&report.target).map(String::as_str);
                    // Preserve any failure over a pass if a flagship has multiple sub-samples.
                    let next = match (current, row.result.as_str()) {
                        (Some("fail"), _) => "fail",
                        (_, other) => other,
                    };
                    per_target.insert(report.target.clone(), next.to_owned());
                }
            }
        }

        let status = if counts.fail == 0 && is_full && !dirty {
            "pass"
        } else {
            "partial"
        };

        host_map.insert(
            report.target.clone(),
            HostStatus {
                target: report.target.clone(),
                status: status.to_owned(),
                mode: Some(report.mode),
                dirty,
                report_sha256: Some(digest),
                counts,
            },
        );

        let categories = cat_map
            .into_iter()
            .map(|(category, (group, counts))| CategoryRow {
                category,
                group,
                counts,
            })
            .collect();
        categories_by_host.push(HostCategories {
            target: report.target.clone(),
            categories,
        });

        let mut clusters: Vec<_> = diag_groups.into_iter().collect();
        clusters.sort_by(|a, b| b.1.0.cmp(&a.1.0).then_with(|| a.0.cmp(&b.0)));
        for (diag, (count, example)) in clusters.into_iter().take(20) {
            failure_clusters.push(FailureCluster {
                target: report.target.clone(),
                count,
                diagnostic: diag,
                example,
            });
        }
    }

    let commit = commit.ok_or("could not determine commit SHA")?;

    let mut hosts = Vec::new();
    for &target in HOSTED_TARGETS {
        if let Some(existing) = host_map.remove(target) {
            hosts.push(existing);
        } else {
            hosts.push(HostStatus {
                target: target.to_owned(),
                status: "not_run".to_owned(),
                mode: None,
                dirty: false,
                report_sha256: None,
                counts: OutcomeCounts::default(),
            });
        }
    }
    // Keep any extra non-standard target reports if supplied.
    hosts.extend(host_map.into_values());

    let host_lookup: BTreeMap<&str, &HostStatus> =
        hosts.iter().map(|h| (h.target.as_str(), h)).collect();

    let gate_targets = |predicate: &dyn Fn(&HostStatus) -> &'static str| {
        HOSTED_TARGETS
            .iter()
            .map(|&t| {
                let st = host_lookup
                    .get(t)
                    .map(|h| predicate(h))
                    .unwrap_or("not_run");
                (t.to_owned(), st.to_owned())
            })
            .collect::<BTreeMap<String, String>>()
    };

    let gates = vec![
        GateRow {
            id: "RC-REPOSITORY".to_owned(),
            label: "Codebase health".to_owned(),
            subtitle: "Formatting, lints, workspace build, and stage boundaries".to_owned(),
            targets: HOSTED_TARGETS
                .iter()
                .map(|&t| {
                    (
                        t.to_owned(),
                        if repo_checks_passed { "pass" } else { "not_run" }.to_owned(),
                    )
                })
                .collect(),
            note: "Formatting, clippy, workspace build, and architectural boundary checks."
                .to_owned(),
        },
        GateRow {
            id: "RC-SOURCE-SEMANTICS".to_owned(),
            label: "Language & proofs".to_owned(),
            subtitle: "Types, ownership, borrows, proofs, and termination".to_owned(),
            targets: gate_targets(&|h| {
                if h.status == "not_run" {
                    "not_run"
                } else if h.counts.fail == 0 && h.counts.pass > 0 && h.counts.rejected > 0 {
                    "partial"
                } else {
                    "open"
                }
            }),
            note: "Requires both sample-gate and full workspace nextest integration suites."
                .to_owned(),
        },
        GateRow {
            id: "RC-BUILD-AND-PACKAGES".to_owned(),
            label: "Build & packages".to_owned(),
            subtitle: "build.omg, dependencies, lockfiles, and permission reviews".to_owned(),
            targets: gate_targets(&|h| {
                if h.status == "not_run" {
                    "not_run"
                } else {
                    "partial"
                }
            }),
            note: "Requires project-build, package-compilation, package-manager, review-evidence, and sibling build crate nextest + doctest runs."
                .to_owned(),
        },
        GateRow {
            id: "RC-NATIVE-MATRIX".to_owned(),
            label: "Native executables".to_owned(),
            subtitle: "Real binaries on each OS matching the Psi interpreter".to_owned(),
            targets: gate_targets(&|h| {
                if h.status == "not_run" {
                    "not_run"
                } else if full_gate_targets.contains(&h.target)
                    && h.counts.fail == 0
                    && h.counts.pass > 0
                    && !h.dirty
                {
                    "pass"
                } else {
                    "open"
                }
            }),
            note: "Matching-host native execution agreeing with Psi; cross-target bytes do not close this gate."
                .to_owned(),
        },
        GateRow {
            id: "RC-DIAGNOSTICS".to_owned(),
            label: "Error messages".to_owned(),
            subtitle: "Invalid programs fail with the right compile-time error".to_owned(),
            targets: gate_targets(&|h| {
                if h.status == "not_run" {
                    "not_run"
                } else if full_gate_targets.contains(&h.target) && h.counts.fail == 0 && h.counts.rejected > 0 && !h.dirty {
                    "pass"
                } else {
                    "open"
                }
            }),
            note: "Intended-invalid samples must fail at their expected compile-time error."
                .to_owned(),
        },
        GateRow {
            id: "RC-REPRESENTATIVE-PROGRAMS".to_owned(),
            label: "Full sample suite".to_owned(),
            subtitle: "Unfiltered samples/ programs match expected outputs".to_owned(),
            targets: gate_targets(&|h| {
                if h.status == "not_run" {
                    "not_run"
                } else if full_gate_targets.contains(&h.target)
                    && h.counts.fail == 0
                    && h.counts.pass > 0
                    && !h.dirty
                {
                    "pass"
                } else {
                    "open"
                }
            }),
            note: "Unfiltered sample-gate on each required host with result categories inspected."
                .to_owned(),
        },
    ];

    let flagship_programs = FLAGSHIP_PROGRAMS
        .iter()
        .map(|&(name, path, desc)| {
            let mut results = BTreeMap::new();
            let observed = flagship_results.get(path);
            for &target in HOSTED_TARGETS {
                let state = observed
                    .and_then(|m| m.get(target))
                    .cloned()
                    .unwrap_or_else(|| "not_run".to_owned());
                results.insert(target.to_owned(), state);
            }
            FlagshipRow {
                name: name.to_owned(),
                path: path.to_owned(),
                description: desc.to_owned(),
                results,
            }
        })
        .collect();

    Ok(StatusSnapshot {
        schema_version: SCHEMA_VERSION,
        commit,
        profile,
        release_url,
        inventory,
        features,
        hosts,
        gates,
        categories_by_host,
        failure_clusters,
        flagship_programs,
        benchmarks: None,
    })
}

pub fn run(args: &[String]) -> Result<(), u8> {
    let opts = parse_args(args).map_err(|msg| {
        eprintln!("status-pack: {msg}");
        2
    })?;
    let root = repo_root()?;
    let head = git(&root, &["rev-parse", "HEAD"]).map_err(|e| {
        eprintln!("status-pack: {e}");
        1
    })?;
    let inventory = scan_repo_inventory(&root, head.trim()).map_err(|e| {
        eprintln!("status-pack: {e}");
        1
    })?;
    let features = load_and_validate_features(&root).map_err(|e| {
        eprintln!("status-pack: {e}");
        1
    })?;

    let mut reports = Vec::new();
    for path in &opts.sample_gates {
        let bytes = fs::read(path).map_err(|e| {
            eprintln!("status-pack: {}: {e}", path.display());
            1
        })?;
        let report: SampleGateReport = serde_json::from_slice(&bytes).map_err(|e| {
            eprintln!(
                "status-pack: {}: invalid sample-gate JSON: {e}",
                path.display()
            );
            1
        })?;
        let digest = execution::digest(path).map_err(|e| {
            eprintln!("status-pack: {e}");
            1
        })?;
        reports.push((report, digest));
    }

    let commit = match opts.commit {
        Some(c) => Some(c),
        None if reports.is_empty() => Some(head.trim().to_owned()),
        None => None,
    };

    let snapshot = pack_reports(
        reports,
        inventory,
        features,
        opts.profile,
        commit,
        opts.release_url,
        opts.allow_dirty,
        opts.repo_checks_passed,
    )
    .map_err(|e| {
        eprintln!("status-pack: {e}");
        1
    })?;

    if let Some(parent) = opts
        .output_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
    {
        fs::create_dir_all(parent).map_err(|e| {
            eprintln!("status-pack: {}: {e}", parent.display());
            1
        })?;
    }
    let json = serde_json::to_string_pretty(&snapshot).map_err(|e| {
        eprintln!("status-pack: serialize failed: {e}");
        1
    })?;
    fs::write(&opts.output_path, format!("{json}\n")).map_err(|e| {
        eprintln!("status-pack: {}: {e}", opts.output_path.display());
        1
    })?;
    println!(
        "status-pack: wrote {} ({} hosts reported, {} samples in repo)",
        opts.output_path.display(),
        opts.sample_gates.len(),
        snapshot.inventory.total_samples
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_report(commit: &str, target: &str, dirty: Option<&str>) -> SampleGateReport {
        SampleGateReport {
            commit: commit.to_owned(),
            dirty_inputs_sha256: dirty.map(str::to_owned),
            target: target.to_owned(),
            mode: GateMode::Full.name().to_owned(),
            filtered: false,
            samples: vec![
                SampleRow {
                    sample: "samples/programs/arithmetic/wrapping_square_sum".to_owned(),
                    result: "pass".to_owned(),
                    detail: "(exit 0)".to_owned(),
                },
                SampleRow {
                    sample: "samples/spec/language/length/invalid_local".to_owned(),
                    result: "fail".to_owned(),
                    detail: "error: cannot prove operation safety for `window`".to_owned(),
                },
                SampleRow {
                    sample: "samples/spec/language/length/local".to_owned(),
                    result: "rejected".to_owned(),
                    detail: String::new(),
                },
                SampleRow {
                    sample: "samples/spec/verification/proof_goal_form/incomplete".to_owned(),
                    result: "incomplete".to_owned(),
                    detail: String::new(),
                },
                SampleRow {
                    sample: "samples/programs/gui/window_demo".to_owned(),
                    result: "not-host-runnable".to_owned(),
                    detail: "requires desktop display".to_owned(),
                },
            ],
        }
    }

    fn test_inventory() -> RepoInventory {
        RepoInventory {
            paths: sample_report("aaa", "linux_x86_64", None)
                .samples
                .into_iter()
                .map(|r| r.sample)
                .collect(),
            clean_revision: Some("aaa".to_owned()),
            total_samples: 5,
            groups: BTreeMap::from([("cli".to_owned(), 4), ("gui".to_owned(), 1)]),
        }
    }

    #[test]
    fn gate_report_requires_a_mode() {
        let report = r#"{"commit":"abc","target":"linux_x86_64","check_only":false,"samples":[]}"#;
        assert!(serde_json::from_str::<SampleGateReport>(report).is_err());
    }

    #[test]
    fn native_rejected_and_reviewed_do_not_count_as_failures() {
        let mut counts = OutcomeCounts::default();
        counts.record("pass");
        counts.record("rejected");
        counts.record("native-rejected");
        counts.record("checked");
        counts.record("reviewed");
        counts.record("incomplete");
        counts.record("no-oracle");
        counts.record("not-host-runnable");
        assert_eq!(counts.total, 8);
        assert_eq!(counts.pass, 1);
        assert_eq!(counts.rejected, 2);
        assert_eq!(counts.checked, 2);
        assert_eq!(counts.incomplete, 1);
        assert_eq!(counts.no_oracle, 1);
        assert_eq!(counts.not_host_runnable, 1);
        assert_eq!(counts.fail, 0);
    }

    #[test]
    fn only_complete_full_runs_can_close_sample_gates() {
        let check = |modify: fn(&mut SampleGateReport), expected: &str| {
            let mut report = sample_report("aaa", "linux_x86_64", None);
            report.samples[1].result = "rejected".to_owned();
            modify(&mut report);
            let snapshot = pack_reports(
                vec![(report, "digest".to_owned())],
                test_inventory(),
                vec![],
                "dev".to_owned(),
                None,
                None,
                true,
                false,
            )
            .unwrap();
            for gate in [
                "RC-NATIVE-MATRIX",
                "RC-REPRESENTATIVE-PROGRAMS",
                "RC-DIAGNOSTICS",
            ] {
                let row = snapshot.gates.iter().find(|row| row.id == gate).unwrap();
                assert_eq!(row.targets["linux_x86_64"], expected, "{gate}");
            }
        };
        check(|r| r.samples.reverse(), "pass");
        check(|r| r.mode = "full".to_owned(), "open");
        check(|r| r.samples.truncate(1), "open");
        check(|r| r.samples.clear(), "open");
        check(
            |r| r.samples[1].sample = r.samples[0].sample.clone(),
            "open",
        );
        check(|r| r.samples[1].sample = "unrelated".to_owned(), "open");
        check(|r| r.filtered = true, "open");
        check(|r| r.mode = GateMode::CheckOnly.name().to_owned(), "open");
        check(|r| r.mode = GateMode::SourceOnly.name().to_owned(), "open");
        check(|r| r.dirty_inputs_sha256 = Some("dirty".to_owned()), "open");
        check(|r| r.commit = "other".to_owned(), "open");
    }

    #[test]
    fn refuses_mismatched_commits() {
        let a = (sample_report("aaa", "linux_x86_64", None), "h1".to_owned());
        let b = (
            sample_report("bbb", "windows_x86_64", None),
            "h2".to_owned(),
        );
        let err = pack_reports(
            vec![a, b],
            test_inventory(),
            Vec::new(),
            "release".to_owned(),
            None,
            None,
            false,
            false,
        )
        .unwrap_err();
        assert!(err.contains("mismatched commits"));
    }

    #[test]
    fn refuses_dirty_report_without_flag_and_marks_dirty_with_flag() {
        let r = (
            sample_report("aaa", "linux_x86_64", Some("deadbeef")),
            "h1".to_owned(),
        );
        let err = pack_reports(
            vec![r],
            test_inventory(),
            Vec::new(),
            "release".to_owned(),
            None,
            None,
            false,
            false,
        )
        .unwrap_err();
        assert!(err.contains("dirty worktree"));

        let r2 = (
            sample_report("aaa", "linux_x86_64", Some("deadbeef")),
            "h1".to_owned(),
        );
        let snap = pack_reports(
            vec![r2],
            test_inventory(),
            Vec::new(),
            "release".to_owned(),
            None,
            None,
            true,
            false,
        )
        .unwrap();
        let linux = snap
            .hosts
            .iter()
            .find(|h| h.target == "linux_x86_64")
            .unwrap();
        assert!(linux.dirty);
        assert_eq!(linux.status, "partial");
    }

    #[test]
    fn separates_outcomes_clusters_failures_and_marks_unrun_targets() {
        let r = (
            sample_report("abc123", "windows_x86_64", None),
            "sha1".to_owned(),
        );
        let snap = pack_reports(
            vec![r],
            test_inventory(),
            Vec::new(),
            "release".to_owned(),
            None,
            Some("https://example.com/release".to_owned()),
            false,
            true,
        )
        .unwrap();

        assert_eq!(snap.hosts.len(), HOSTED_TARGETS.len());
        let mac_x64 = snap
            .hosts
            .iter()
            .find(|h| h.target == "macos_x86_64")
            .unwrap();
        assert_eq!(mac_x64.status, "not_run");
        let win = snap
            .hosts
            .iter()
            .find(|h| h.target == "windows_x86_64")
            .unwrap();
        assert_eq!(win.counts.pass, 1);
        assert_eq!(win.counts.rejected, 1);
        assert_eq!(win.counts.incomplete, 1);
        assert_eq!(win.counts.not_host_runnable, 1);
        assert_eq!(win.counts.fail, 1);
        assert_eq!(win.status, "partial");

        let arm = snap
            .hosts
            .iter()
            .find(|h| h.target == "windows_arm64")
            .unwrap();
        assert_eq!(arm.status, "not_run");

        assert_eq!(snap.failure_clusters.len(), 1);
        assert_eq!(
            snap.failure_clusters[0].diagnostic,
            "cannot prove operation safety for <name>"
        );

        let demo = snap
            .flagship_programs
            .iter()
            .find(|f| f.name == "window_demo")
            .unwrap();
        assert_eq!(demo.results["windows_x86_64"], "not-host-runnable");
        assert_eq!(demo.results["linux_x86_64"], "not_run");
    }
}
