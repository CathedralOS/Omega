/*
Support module for `bench`: parses `tools/bench/apps.json` (`omega-bench-apps/2`),
manages the shared host git checkout cache, rolls pinned upstream revisions
(`xtask bench roll`), and measures real-app compiler throughput and
`--timings-tsv` stage medians (`xtask bench apps`).
*/

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

use serde_json::Value;

#[derive(Debug, Clone)]
pub(super) struct ComparatorSpec {
    pub repo: Option<String>,
    pub revision: Option<String>,
}

#[derive(Debug, Clone)]
pub(super) struct AppEntry {
    pub id: String,
    pub name: String,
    pub summary: String,
    pub pillar: bool, // True for the 5 real-application pillars run by `bench pillars`.
    pub kind: String,
    pub source: AppSource,
    pub manifest: String, // Path relative to the resolved app root (`.omg` file or proof corpus directory).
    pub comparator: Option<ComparatorSpec>,
    pub private: bool, // Private repos skip cleanly instead of failing when unavailable on a host.
    pub posix_only: bool, // Skipped on Windows hosts in `bench apps`.
}

#[derive(Debug, Clone)]
pub(super) enum AppSource {
    InTree,
    Git {
        repo: String,
        https_repo: Option<String>,
        revision: String,
        sibling_dir: Option<String>,
    },
}

pub(super) struct AppsRunOptions<'a> {
    pub omega: &'a Path,
    pub out_dir: &'a Path,
    pub out_file: Option<&'a str>,
    pub mode: &'a str,
    pub runs: u64,
    pub warmup: Option<u64>,
    pub stage_runs: Option<u64>,
    pub only: Option<&'a str>,
    pub target: Option<&'a str>,
    pub list_only: bool,
    pub use_local_head: bool,
    pub app_dirs: &'a BTreeMap<String, PathBuf>,
}

#[derive(Debug, Clone)]
struct StageSample {
    scope: String,
    stage: String,
    elapsed_us: u64,
    measurements: u64,
    input_units: Option<u64>,
    input_kind: String,
    output_units: Option<u64>,
    output_kind: String,
}

#[derive(Debug, Default, Clone)]
struct WorkCounters {
    kernel_verifications: u64,
    join_prepares: u64,
    join_plan_discards: u64,
    result_summary_evals: u64,
    compile_time_judgments: u64,
    lowered_machines: u64,
}

pub(super) enum ResolvedApp {
    Ready(PathBuf),
    Skipped(String),
}

pub(super) fn shared_bench_cache_dir(root: &Path) -> PathBuf {
    if let Some(explicit) = std::env::var_os("OMEGA_BENCH_CACHE") {
        let p = PathBuf::from(explicit);
        if !p.as_os_str().is_empty() {
            return p;
        }
    }
    if let Some(base) = super::host_artifact_store_base() {
        return base.join("omega-bench-cache");
    }
    root.join(".agents/bench-apps")
}

pub(super) fn load_apps_manifest(root: &Path) -> Result<Vec<AppEntry>, String> {
    let manifest_path = root.join("tools/bench/apps.json");
    let raw = fs::read_to_string(&manifest_path)
        .map_err(|e| format!("read {}: {e}", manifest_path.display()))?;
    parse_apps_manifest(&raw)
}

pub(super) fn parse_apps_manifest(raw: &str) -> Result<Vec<AppEntry>, String> {
    let doc: Value = serde_json::from_str(raw).map_err(|e| format!("parse apps.json: {e}"))?;
    let schema = doc
        .get("schema")
        .and_then(Value::as_str)
        .ok_or("apps.json missing `schema`")?;
    if schema != "omega-bench-apps/2" {
        return Err(format!(
            "unsupported apps.json schema `{schema}` (expected `omega-bench-apps/2`)"
        ));
    }
    let apps = doc
        .get("apps")
        .and_then(Value::as_array)
        .ok_or("apps.json missing `apps` array")?;
    let mut entries = Vec::with_capacity(apps.len());
    for (app_index, app_entry) in apps.iter().enumerate() {
        let required_string = |key: &str| -> Result<String, String> {
            app_entry
                .get(key)
                .and_then(Value::as_str)
                .map(str::to_owned)
                .ok_or_else(|| format!("apps[{app_index}] missing string `{key}`"))
        };
        let id = required_string("id")?;
        let name = required_string("name")?;
        let summary = required_string("summary")?;
        let manifest = required_string("manifest")?;
        let required_bool = |key: &str| {
            app_entry
                .get(key)
                .and_then(Value::as_bool)
                .ok_or_else(|| format!("apps[{app_index}] missing boolean `{key}`"))
        };
        let pillar = required_bool("pillar")?;
        let kind = required_string("kind")?;
        let private = required_bool("private")?;
        let posix_only = required_bool("posix_only")?;
        let comparator = app_entry
            .get("comparator")
            .and_then(Value::as_object)
            .map(|c| ComparatorSpec {
                repo: c.get("repo").and_then(Value::as_str).map(str::to_owned),
                revision: c.get("revision").and_then(Value::as_str).map(str::to_owned),
            });
        let source = match required_string("source")?.as_str() {
            "in_tree" => AppSource::InTree,
            "git" => AppSource::Git {
                repo: required_string("repo")?,
                https_repo: app_entry
                    .get("https_repo")
                    .and_then(Value::as_str)
                    .map(str::to_owned),
                revision: required_string("revision")?,
                sibling_dir: app_entry
                    .get("sibling_dir")
                    .and_then(Value::as_str)
                    .map(str::to_owned),
            },
            other => {
                return Err(format!(
                    "apps[{app_index}] ({id}) has unknown source `{other}` (expected `in_tree` or `git`)"
                ));
            }
        };
        entries.push(AppEntry {
            id,
            name,
            summary,
            pillar,
            kind,
            source,
            manifest,
            comparator,
            private,
            posix_only,
        });
    }
    Ok(entries)
}

/// Update pinned revisions in `tools/bench/apps.json` from upstream `HEAD` / `main`.
pub(super) fn roll_pins(root: &Path, only: Option<&str>) -> Result<(), String> {
    let manifest_path = root.join("tools/bench/apps.json");
    let raw = fs::read_to_string(&manifest_path)
        .map_err(|e| format!("read {}: {e}", manifest_path.display()))?;
    let mut doc: Value = serde_json::from_str(&raw).map_err(|e| format!("parse apps.json: {e}"))?;
    let apps = doc
        .get_mut("apps")
        .and_then(Value::as_array_mut)
        .ok_or("apps.json missing `apps` array")?;

    let mut matched = 0usize;
    let mut updated = 0usize;
    for item in apps.iter_mut() {
        let Some(id) = item.get("id").and_then(Value::as_str).map(str::to_owned) else {
            continue;
        };
        if let Some(filter) = only
            && filter != "all"
            && id != filter
        {
            continue;
        }
        matched += 1;
        if item.get("source").and_then(Value::as_str) != Some("git") {
            println!("  {id:<18} in-tree (tracks Omega HEAD)");
            continue;
        }
        let repo = item
            .get("https_repo")
            .and_then(Value::as_str)
            .or_else(|| item.get("repo").and_then(Value::as_str))
            .ok_or_else(|| format!("app `{id}` missing repo URL"))?
            .to_owned();
        let old_rev = item
            .get("revision")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_owned();
        let latest = resolve_remote_head(&repo)?;
        let old_short = &old_rev[..old_rev.len().min(11)];
        let new_short = &latest[..latest.len().min(11)];
        if old_rev == latest {
            println!("  {id:<18} up to date @ {old_short}");
        } else {
            println!("  {id:<18} {old_short} -> {new_short}");
            if let Some(obj) = item.as_object_mut() {
                obj.insert("revision".to_owned(), Value::String(latest));
            }
            updated += 1;
        }
    }

    if let Some(filter) = only
        && filter != "all"
        && matched == 0
    {
        return Err(format!("unknown app `{filter}` in tools/bench/apps.json"));
    }

    if updated > 0 {
        let formatted =
            serde_json::to_string_pretty(&doc).map_err(|e| format!("serialize apps.json: {e}"))?;
        fs::write(&manifest_path, format!("{formatted}\n"))
            .map_err(|e| format!("write {}: {e}", manifest_path.display()))?;
        println!(
            "\nUpdated {updated} pin(s) in {}. Run `mbx xtask bench pillars` to verify and benchmark.",
            manifest_path.display()
        );
    } else {
        println!("\nAll selected pins in tools/bench/apps.json are already at upstream HEAD.");
    }
    Ok(())
}

fn resolve_remote_head(repo: &str) -> Result<String, String> {
    for reference in ["refs/heads/main", "HEAD"] {
        let remote_listing = Command::new("git")
            .stdin(Stdio::null())
            .args(["ls-remote", repo, reference])
            .output()
            .map_err(|e| format!("spawn git ls-remote {repo}: {e}"))?;
        if remote_listing.status.success() {
            let stdout = String::from_utf8_lossy(&remote_listing.stdout);
            if let Some(first_line) = stdout.lines().next()
                && let Some(commit_sha) = first_line.split_whitespace().next()
                && commit_sha.len() >= 40
            {
                return Ok(commit_sha.to_owned());
            }
        }
    }
    Err(format!("git ls-remote could not resolve HEAD for {repo}"))
}

pub(super) fn run_apps(root: &Path, opts: &AppsRunOptions<'_>) -> Result<PathBuf, String> {
    let entries = load_apps_manifest(root)?;
    if opts.list_only {
        println!("Registered real-app benchmarks (tools/bench/apps.json):");
        for entry in &entries {
            let loc = match &entry.source {
                AppSource::InTree => "in-tree".to_owned(),
                AppSource::Git { repo, revision, .. } => {
                    let short = &revision[..revision.len().min(11)];
                    format!("{repo} @ {short}")
                }
            };
            let priv_tag = if entry.private { " [private]" } else { "" };
            let pillar_tag = if entry.pillar { " [pillar]" } else { "" };
            println!(
                "  {:<18} {}{}{}",
                entry.id, entry.summary, pillar_tag, priv_tag
            );
            println!("                     manifest: {} ({loc})", entry.manifest);
        }
        return Ok(opts.out_dir.to_path_buf());
    }

    let selected: Vec<&AppEntry> = match opts.only {
        Some(filter) => {
            let found: Vec<&AppEntry> = entries.iter().filter(|e| e.id == filter).collect();
            if found.is_empty() {
                let names: Vec<&str> = entries.iter().map(|e| e.id.as_str()).collect();
                return Err(format!(
                    "unknown app `{filter}` (expected one of: {})",
                    names.join(", ")
                ));
            }
            found
        }
        None => entries
            .iter()
            .filter(|e| e.manifest.ends_with(".omg"))
            .collect(),
    };

    fs::create_dir_all(opts.out_dir)
        .map_err(|e| format!("create output dir {}: {e}", opts.out_dir.display()))?;
    let out_dir_abs = opts
        .out_dir
        .canonicalize()
        .map_err(|e| format!("canonicalize {}: {e}", opts.out_dir.display()))?;
    let tsv_name = opts
        .out_file
        .map(str::to_owned)
        .unwrap_or_else(|| format!("apps_{}.tsv", opts.mode));
    let tsv_path = out_dir_abs.join(&tsv_name);

    let warmup = opts.warmup.unwrap_or(if opts.runs >= 2 { 1 } else { 0 });
    let stage_runs = opts.stage_runs.unwrap_or_else(|| opts.runs.min(3));

    let mut tsv_lines = vec![
        "# omega-bench-results/1".to_owned(),
        format!(
            "# suite=apps/1\tmode={}\truns={}\twarmup={}\tstage_runs={}",
            opts.mode, opts.runs, warmup, stage_runs
        ),
    ];

    println!(
        "=== Real-App Compiler Benchmarks (mode={}, runs={}, warmup={}, stage_runs={}) ===",
        opts.mode, opts.runs, warmup, stage_runs
    );

    let mut failures = Vec::new();
    for entry in selected {
        if entry.posix_only && cfg!(windows) {
            println!(
                "  [SKIP] {} — POSIX-only manifest on Windows host",
                entry.id
            );
            continue;
        }
        if !entry.manifest.ends_with(".omg") {
            println!(
                "  [SKIP] {} — corpus manifest `{}` (run via `mbx xtask bench pillars --only {}`)",
                entry.id, entry.manifest, entry.id
            );
            continue;
        }
        let app_root = match resolve_app_root(root, entry, opts.app_dirs, opts.use_local_head)? {
            ResolvedApp::Ready(path) => path,
            ResolvedApp::Skipped(reason) => {
                println!("  [SKIP] {} — {reason}", entry.id);
                continue;
            }
        };
        let manifest_path = app_root.join(&entry.manifest);
        if !manifest_path.is_file() {
            return Err(format!(
                "app `{}` manifest not found at {}",
                entry.id,
                manifest_path.display()
            ));
        }

        println!("\n--- {} ({}) ---", entry.name, entry.id);
        println!("  manifest: {}", manifest_path.display());

        let scratch_root = out_dir_abs.join(format!("app_scratch_{}", entry.id));

        for w in 0..warmup {
            let build_dir = scratch_root.join(format!("warmup_{w}"));
            if let Err(err) = run_omega_once(
                root,
                opts.omega,
                opts.mode,
                opts.target,
                &manifest_path,
                &build_dir,
                false,
            ) {
                eprintln!("  [FAIL] {} warmup failed: {err}", entry.id);
                failures.push(entry.id.clone());
                break;
            }
        }
        if failures.last().is_some_and(|id| id == &entry.id) {
            continue;
        }

        let mut wall_ns_samples = Vec::with_capacity(opts.runs as usize);
        let mut failed = false;
        for r in 0..opts.runs {
            let build_dir = scratch_root.join(format!("run_{r}"));
            match run_omega_once(
                root,
                opts.omega,
                opts.mode,
                opts.target,
                &manifest_path,
                &build_dir,
                false,
            ) {
                Ok((wall_ns, _)) => wall_ns_samples.push(wall_ns),
                Err(err) => {
                    eprintln!("  [FAIL] {} run {r} failed: {err}", entry.id);
                    failures.push(entry.id.clone());
                    failed = true;
                    break;
                }
            }
        }
        if failed {
            continue;
        }

        let mut stage_runs_samples: Vec<(Vec<StageSample>, WorkCounters)> =
            Vec::with_capacity(stage_runs as usize);
        for s in 0..stage_runs {
            let build_dir = scratch_root.join(format!("stage_{s}"));
            match run_omega_once(
                root,
                opts.omega,
                opts.mode,
                opts.target,
                &manifest_path,
                &build_dir,
                true,
            ) {
                Ok((_, stderr)) => {
                    let parsed = parse_timings_stderr(&stderr);
                    stage_runs_samples.push(parsed);
                }
                Err(err) => {
                    eprintln!("  [FAIL] {} stage run {s} failed: {err}", entry.id);
                    failures.push(entry.id.clone());
                    failed = true;
                    break;
                }
            }
        }
        let _ = fs::remove_dir_all(&scratch_root);
        if failed {
            continue;
        }

        wall_ns_samples.sort_unstable();
        let wall_min = wall_ns_samples[0];
        let wall_max = *wall_ns_samples.last().unwrap();
        let wall_med = wall_ns_samples[wall_ns_samples.len() / 2];
        let spread_pct = if wall_med > 0 {
            ((wall_max - wall_min) as f64 / wall_med as f64) * 100.0
        } else {
            0.0
        };
        println!(
            "  wall: median={:.1} ms  min={:.1} ms  max={:.1} ms  spread={:.1}%",
            wall_med as f64 / 1e6,
            wall_min as f64 / 1e6,
            wall_max as f64 / 1e6,
            spread_pct
        );

        let (median_stages, counters) = aggregate_stage_medians(&stage_runs_samples);
        tsv_lines.push(format!(
            "W\t{}\tPASS\t{wall_med}\t0\t0\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{stage_runs}\t{wall_min}\t{wall_max}",
            entry.id,
            counters.kernel_verifications,
            counters.join_prepares,
            counters.join_plan_discards,
            counters.result_summary_evals,
            counters.compile_time_judgments,
            counters.lowered_machines,
            opts.runs,
        ));

        println!(
            "  {:<12} {:<36} {:>9} {:>14} {:>14}",
            "scope", "stage", "wall_ms", "input_work", "rate"
        );
        for st in &median_stages {
            let ms = st.elapsed_us as f64 / 1000.0;
            let input_col = match st.input_units {
                Some(u) if !st.input_kind.is_empty() => format!("{u} {}", st.input_kind),
                Some(u) => format!("{u}"),
                None => "-".to_owned(),
            };
            let rate_col = match st.input_units {
                Some(u) if st.elapsed_us > 0 => {
                    let rate = (u as f64) / (st.elapsed_us as f64 / 1e6);
                    if rate >= 1_000_000.0 {
                        format!("{:.2}M {}/s", rate / 1e6, st.input_kind)
                    } else if rate >= 1_000.0 {
                        format!("{:.1}k {}/s", rate / 1e3, st.input_kind)
                    } else {
                        format!("{:.1} {}/s", rate, st.input_kind)
                    }
                }
                _ => "-".to_owned(),
            };
            println!(
                "  {:<12} {:<36} {:>8.1}ms {:>14} {:>14}",
                st.scope, st.stage, ms, input_col, rate_col
            );
            tsv_lines.push(format!(
                "S\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                entry.id,
                st.scope,
                st.stage,
                st.elapsed_us,
                st.measurements,
                st.input_units.map(|u| u.to_string()).unwrap_or_default(),
                st.input_kind,
                st.output_units.map(|u| u.to_string()).unwrap_or_default(),
                st.output_kind,
            ));
        }
    }

    fs::write(&tsv_path, tsv_lines.join("\n") + "\n")
        .map_err(|e| format!("write {}: {e}", tsv_path.display()))?;
    println!("\nWrote real-app benchmark TSV to {}", tsv_path.display());

    if !failures.is_empty() {
        return Err(format!("failed app benchmark(s): {}", failures.join(", ")));
    }
    Ok(tsv_path)
}

pub(super) fn resolve_app_root(
    root: &Path,
    entry: &AppEntry,
    overrides: &BTreeMap<String, PathBuf>,
    use_local_head: bool,
) -> Result<ResolvedApp, String> {
    if let Some(explicit) = overrides.get(&entry.id) {
        let resolved = if explicit.is_absolute() {
            explicit.clone()
        } else {
            root.join(explicit)
        };
        if !resolved.is_dir() {
            return Err(format!(
                "--app-dir {}={} does not exist",
                entry.id,
                resolved.display()
            ));
        }
        return Ok(ResolvedApp::Ready(resolved));
    }

    match &entry.source {
        AppSource::InTree => Ok(ResolvedApp::Ready(root.to_path_buf())),
        AppSource::Git {
            repo,
            https_repo,
            revision,
            sibling_dir,
        } => {
            let sibling_path = sibling_dir
                .as_deref()
                .map(|rel| root.join(rel))
                .filter(|p| p.is_dir());
            if use_local_head && let Some(ref sibling) = sibling_path {
                return Ok(ResolvedApp::Ready(sibling.clone()));
            }
            let cache_dir = shared_bench_cache_dir(root).join("apps").join(&entry.id);
            match ensure_git_checkout(
                &cache_dir,
                repo,
                https_repo.as_deref(),
                revision,
                sibling_path.as_deref(),
            ) {
                Ok(()) => Ok(ResolvedApp::Ready(cache_dir)),
                Err(err) if entry.private => Ok(ResolvedApp::Skipped(format!(
                    "private repo unavailable ({err})"
                ))),
                Err(err) => Err(format!("fetch `{}`: {err}", entry.id)),
            }
        }
    }
}

pub(super) fn ensure_git_checkout(
    cache_dir: &Path,
    repo: &str,
    https_repo: Option<&str>,
    revision: &str,
    sibling_ref: Option<&Path>,
) -> Result<(), String> {
    if let Some(parent) = cache_dir.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
    }
    if !cache_dir.join(".git").exists() {
        let mut urls = vec![repo];
        if let Some(https) = https_repo
            && https != repo
        {
            urls.push(https);
        }
        let mut last_err = String::new();
        let mut cloned = false;
        for url in urls {
            let mut cmd = Command::new("git");
            cmd.stdin(Stdio::null())
                .args(["-c", "core.autocrlf=false", "clone", "--no-checkout"]);
            if let Some(ref_dir) = sibling_ref {
                cmd.arg("--reference-if-able").arg(ref_dir);
            }
            cmd.arg(url).arg(cache_dir);
            let output = cmd.output().map_err(|e| format!("spawn git clone: {e}"))?;
            if output.status.success() {
                cloned = true;
                break;
            }
            last_err = String::from_utf8_lossy(&output.stderr).trim().to_owned();
            let _ = fs::remove_dir_all(cache_dir);
        }
        if !cloned {
            return Err(last_err);
        }
    }

    // Ensure LF line endings on Windows so Omega's lexer never sees stray `\r` bytes.
    let _ = Command::new("git")
        .current_dir(cache_dir)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .args(["config", "core.autocrlf", "false"])
        .status();

    let have_rev = Command::new("git")
        .current_dir(cache_dir)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .args(["cat-file", "-e", &format!("{revision}^{{commit}}")])
        .status()
        .map(|s| s.success())
        .unwrap_or(false);
    if !have_rev {
        let fetch = Command::new("git")
            .current_dir(cache_dir)
            .stdin(Stdio::null())
            .args(["fetch", "--depth", "1", "origin", revision])
            .output()
            .map_err(|e| format!("spawn git fetch: {e}"))?;
        if !fetch.status.success() {
            let fetch2 = Command::new("git")
                .current_dir(cache_dir)
                .stdin(Stdio::null())
                .args(["fetch", "origin"])
                .output()
                .map_err(|e| format!("spawn git fetch origin: {e}"))?;
            if !fetch2.status.success() {
                return Err(String::from_utf8_lossy(&fetch2.stderr).trim().to_owned());
            }
        }
    }

    let checkout = Command::new("git")
        .current_dir(cache_dir)
        .stdin(Stdio::null())
        .args([
            "-c",
            "core.autocrlf=false",
            "checkout",
            "--force",
            "--detach",
            revision,
        ])
        .output()
        .map_err(|e| format!("spawn git checkout: {e}"))?;
    if !checkout.status.success() {
        return Err(String::from_utf8_lossy(&checkout.stderr).trim().to_owned());
    }
    Ok(())
}

fn run_omega_once(
    root: &Path,
    omega: &Path,
    mode: &str,
    target: Option<&str>,
    manifest: &Path,
    build_dir: &Path,
    timings_tsv: bool,
) -> Result<(u64, String), String> {
    if build_dir.exists() {
        let _ = fs::remove_dir_all(build_dir);
    }
    let mut cmd = Command::new(omega);
    cmd.current_dir(root)
        .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
        .stdin(Stdio::null());
    if mode == "check" {
        cmd.arg("--check");
    } else {
        cmd.arg(mode);
    }
    if timings_tsv {
        cmd.arg("--timings-tsv");
    }
    if mode == "build" {
        cmd.arg("--build-dir").arg(build_dir);
    }
    if let Some(t) = target {
        cmd.arg("--target").arg(t);
    }
    cmd.arg(manifest);

    let start = Instant::now();
    let output = cmd.output().map_err(|e| format!("spawn omega: {e}"))?;
    let wall_ns = start.elapsed().as_nanos() as u64;
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    if !output.status.success() {
        let excerpt: String = stderr.lines().take(12).collect::<Vec<_>>().join("\n");
        return Err(format!("exit {}\n{excerpt}", output.status));
    }
    Ok((wall_ns, stderr))
}

fn parse_timings_stderr(stderr: &str) -> (Vec<StageSample>, WorkCounters) {
    let mut stages = Vec::new();
    let mut counters = WorkCounters::default();
    let mut in_stages = false;
    let mut in_counters = false;

    for line in stderr.lines() {
        let trimmed = line.trim();
        if trimmed == "# omega-timings-tsv/1" {
            in_stages = true;
            in_counters = false;
            continue;
        }
        if trimmed == "# omega-timings-counters/1" {
            in_stages = false;
            in_counters = true;
            continue;
        }
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let cols: Vec<&str> = trimmed.split('\t').collect();
        if in_stages && cols.len() >= 4 {
            if cols[0] == "scope" {
                continue;
            }
            let Ok(elapsed_us) = cols[2].parse::<u64>() else {
                continue;
            };
            let measurements = cols[3].parse::<u64>().unwrap_or(1);
            let input_units = cols.get(4).and_then(|s| s.parse::<u64>().ok());
            let input_kind = cols.get(5).copied().unwrap_or("").to_owned();
            let output_units = cols.get(6).and_then(|s| s.parse::<u64>().ok());
            let output_kind = cols.get(7).copied().unwrap_or("").to_owned();
            stages.push(StageSample {
                scope: cols[0].to_owned(),
                stage: cols[1].to_owned(),
                elapsed_us,
                measurements,
                input_units,
                input_kind,
                output_units,
                output_kind,
            });
        } else if in_counters && cols.len() >= 2 {
            let counter_value = cols[1].parse::<u64>().unwrap_or(0);
            match cols[0] {
                "kernel_verifications" => counters.kernel_verifications = counter_value,
                "join_prepares" => counters.join_prepares = counter_value,
                "join_plan_discards" => counters.join_plan_discards = counter_value,
                "result_summary_evals" => counters.result_summary_evals = counter_value,
                "compile_time_judgments" => counters.compile_time_judgments = counter_value,
                "lowered_machines" => counters.lowered_machines = counter_value,
                _ => {}
            }
        }
    }
    (stages, counters)
}

fn aggregate_stage_medians(
    runs: &[(Vec<StageSample>, WorkCounters)],
) -> (Vec<StageSample>, WorkCounters) {
    let Some((first_stages, first_counters)) = runs.first() else {
        return (Vec::new(), WorkCounters::default());
    };
    let mut median_stage_samples = Vec::with_capacity(first_stages.len());
    for (stage_index, first_stage_sample) in first_stages.iter().enumerate() {
        let mut elapsed_microseconds: Vec<u64> = runs
            .iter()
            .filter_map(|(stages, _)| {
                stages
                    .get(stage_index)
                    .map(|stage_sample| stage_sample.elapsed_us)
            })
            .collect();
        elapsed_microseconds.sort_unstable();
        let median_microseconds = elapsed_microseconds
            .get(elapsed_microseconds.len() / 2)
            .copied()
            .unwrap_or(first_stage_sample.elapsed_us);
        let mut sample = first_stage_sample.clone();
        sample.elapsed_us = median_microseconds;
        median_stage_samples.push(sample);
    }
    (median_stage_samples, first_counters.clone())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn apps_manifest_requires_version_two_and_explicit_fields() {
        let mut manifest: Value =
            serde_json::from_str(include_str!("../../bench/apps.json")).unwrap();
        for key in ["pillar", "kind", "private", "posix_only"] {
            let mut incomplete = manifest.clone();
            incomplete["apps"][0].as_object_mut().unwrap().remove(key);
            let error = parse_apps_manifest(&incomplete.to_string()).unwrap_err();
            assert!(error.contains(key), "{error}");
        }
        manifest["schema"] = "omega-bench-apps/1".into();
        assert!(parse_apps_manifest(&manifest.to_string()).is_err());
    }

    #[test]
    fn apps_manifest_parses_checked_in_schema() {
        let root = crate::repo_root().expect("repo root");
        let entries = load_apps_manifest(&root).expect("load tools/bench/apps.json");
        let ids: Vec<&str> = entries.iter().map(|e| e.id.as_str()).collect();
        assert_eq!(
            ids,
            vec![
                "omega_self_host",
                "squalr",
                "omega_prism",
                "omega_tensor",
                "omega_proofs"
            ]
        );
        assert!(entries.iter().all(|e| e.pillar));
    }

    #[test]
    fn parse_timings_stderr_extracts_stages_and_counters() {
        let stderr = "\
# omega-timings-tsv/1
scope\tstage\telapsed_us\tmeasurements\tinput_units\tinput_kind\toutput_units\toutput_kind
psi\t00_lex\t1200\t1\t50000\tbytes\t9000\ttokens
native\t03_allocate\t45000\t1\t12000\tinsns\t12000\tinsns
# omega-timings-counters/1
lowered_machines\t42
";
        let (stages, counters) = parse_timings_stderr(stderr);
        assert_eq!(stages.len(), 2);
        assert_eq!(stages[0].stage, "00_lex");
        assert_eq!(stages[0].input_units, Some(50000));
        assert_eq!(stages[1].elapsed_us, 45000);
        assert_eq!(counters.lowered_machines, 42);
    }
}
