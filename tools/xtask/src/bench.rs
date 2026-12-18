/*
Benchmark driver and dashboard schema validator (`cargo xtask bench`).

We wrap Omega's pure-Omega benchmark harness (`tools/bench/build.omg`) and
GitHub Pages dashboard (`wiki/benchmarks/`) behind one CLI:

- `suite`, `runtime`, `diff`, `runtime-diff`, and `collect` invoke `omega run`
  with explicit read-only/read-write directory mounts (`--run-directories-*`)
  and `ProgramLaunch` grants so the Omega harness executes inside the normal
  sandbox. For `runtime`, we build the 5 frozen kernels (`RUNTIME_KERNELS`),
  optionally discover or build the Rust `lexing_lexer_timing` comparator, and
  verify `omega_lexer` native/Psi agreement directly on the host so the nested
  `ProgramLaunch` sandbox never has to stage the full self-host compiler tree.
- `collect` hashes the `omega` and `rust_lexer` binaries natively in Rust
  (~0.1s vs ~31s in interpreted Psi), runs `collect-dashboard`, stamps pillar
  revisions into the latest history entry, and immediately validates the host
  JSON.
- `apps`/`roll` delegate to `bench_apps`, `pillars` delegates to
  `bench_pillars`, `gate` delegates to `bench_gate`, `all` chains
  `suite -> runtime -> pillars -> collect -> validate`, and `validate` checks
  `wiki/benchmarks/data/index.json`, every referenced host JSON, and
  `wiki/benchmarks/benchmarks.js` (`node --check` or `deno check`).
*/

/*
Scope boundary:

We expect a built release `omega` binary (`target/release/omega[.exe]` or
`--omega <path>`) and do not compile `omega` ourselves. Remote LAN-VM benchmark
scheduling and artifact fetching live in `vm::orchestrate::run_bench_refresh`.
*/

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

#[path = "bench_apps.rs"]
mod bench_apps;
#[path = "bench_gate.rs"]
mod bench_gate;
#[path = "bench_pillars.rs"]
mod bench_pillars;

use serde_json::Value;

use crate::execution::digest;
use crate::repo_root;
use crate::repository::git;

const PSI_WORK_BUDGET: &str = "100000000";
const RUNTIME_KERNELS: &[&str] = &[
    "omega_lexer",
    "numerical",
    "aggregate_memory",
    "call_heavy",
    "simd",
];

fn usage() -> &'static str {
    "\
usage: cargo xtask bench <subcommand> [options]

subcommands:
  stats         Run build --stats for --only <root.omg> (--runs defaults to 1)
  suite         Run compiler throughput benchmarks (suite/v1) via tools/bench/build.omg
  apps          Run real-application compiler benchmarks from tools/bench/apps.json
  pillars       Run the 5 real-application benchmark pillars and emit pillar JSONs
  roll          Roll pinned revisions in tools/bench/apps.json to upstream HEAD (--only <id|all>)
  runtime       Build frozen kernels, stage rust_lexer if present, and run runtime/v1
  diff          Stage-by-stage diff of two suite/v1 TSV files via tools/bench/build.omg
  runtime-diff  Kernel-by-kernel diff of two runtime/v1 TSV files via tools/bench/build.omg
  gate          Fail non-zero on compile wall-time, peak-RSS, or scaling regressions
  collect       Compute binary SHA-256 natively, update dashboard JSON, and validate
  all           Run suite -> runtime -> pillars -> optional collect -> validate in one command
  validate      Validate wiki/benchmarks/data/index.json, host JSONs, and dashboard JS

common options:
  --omega <path>          Path to omega binary (default: target/release/omega[.exe])
  --out-dir <dir>         Output directory for TSVs and kernel binaries (default: build/bench-out)
  --only <name>           Filter to one workload/family (suite), kernel (runtime), or pillar (pillars/roll)
  --runs <1..15>          Measured repetitions (suite/pillars default: 3; runtime default: 5)
  --warmup <0..5>         Untimed warmup runs discarded before measurement
  --stage-runs <1..15>    Instrumented --timings-tsv runs (suite only)
  --mode <check|build>    Suite mode (default: build)
  --target <target>       Explicit hosted target (suite only)
  --iters <N>             Override kernel iteration count (runtime only)
  --rust-lexer <path>     Path to Rust Psi 00 lexing_lexer_timing binary
  --build-rust-lexer      Build lexing_lexer_timing via mbx bench --no-run if absent
  --skip-verify           Skip native/Psi verification before runtime timing
  --skip-rust-lexer       Skip Rust Psi 00 head-to-head comparison
  --skip-kernel-build     Reuse prebuilt kernels in <out-dir>/bins/
  --skip-pillars          Skip the 5-pillar suite during `all`
  --data-file <path>      Target host JSON under wiki/benchmarks/data/ (collect/all)
  --compile-tsv <path>    Input # omega-bench-results/1 TSV (collect)
  --runtime-tsv <path>    Input # omega-runtime-bench-results/1 TSV (collect)
  --build-wall-s <sec>    Compiler release build wall seconds (collect/all)
  --revision <sha>        Git revision recorded in JSON (default: HEAD short-11)
  --date <YYYY-MM-DD>     UTC date recorded in JSON (default: HEAD commit date)
  --profile <id>          Dashboard profile id (default: omega-in-rust)
  --profile-name <name>   Dashboard profile display name
  --app-json <path>       Repeatable app benchmark carveout JSON (collect/all)
  --replace-apps          Replace existing app carveouts instead of merging
  --app-dir <id=path>     Override local checkout directory for one app (apps/pillars)
  --use-local-head        Use local sibling checkout HEAD instead of pinned SHA (apps/pillars)
  --list                  List registered real-app benchmarks and exit (apps)
  --data-dir <dir>        Directory to validate (default: wiki/benchmarks/data)
  --skip-js-check         Skip deno/node syntax check of wiki/benchmarks/benchmarks.js
  --baseline <path>       Baseline TSV or host JSON for `diff`, `runtime-diff`, or `gate`
  --candidate <path>      Candidate TSV or host JSON for `diff`, `runtime-diff`, or `gate` (gate runs `suite` if omitted)
  --max-wall-pct <pct>    Max allowed compile wall regression % for `gate` (default: 15.0)
  --max-rss-pct <pct>     Max allowed peak RSS regression % for `gate` (default: 20.0)
  --min-wall-ms <ms>      Minimum wall ms before wall % gate applies (default: 5.0)
  --allow-superlinear     Do not fail `gate` on 16x/1x superlinear scaling regressions"
}

#[derive(Debug, Default)]
struct BenchArgs {
    omega: Option<PathBuf>,
    out_dir: Option<PathBuf>,
    out_file: Option<String>,
    mode: Option<String>,
    runs: Option<u64>,
    runtime_runs: Option<u64>,
    warmup: Option<u64>,
    stage_runs: Option<u64>,
    only: Option<String>,
    target: Option<String>,
    iters: Option<u64>,
    timeout_ms: Option<u64>,
    rust_lexer: Option<PathBuf>,
    build_rust_lexer: bool,
    skip_verify: bool,
    skip_rust_lexer: bool,
    skip_kernel_build: bool,
    skip_pillars: bool,
    data_file: Option<PathBuf>,
    compile_tsv: Option<PathBuf>,
    runtime_tsv: Option<PathBuf>,
    build_wall_s: Option<String>,
    revision: Option<String>,
    date: Option<String>,
    profile: Option<String>,
    profile_name: Option<String>,
    app_jsons: Vec<PathBuf>,
    replace_apps: bool,
    app_dirs: BTreeMap<String, PathBuf>,
    use_local_head: bool,
    list_only: bool,
    data_dir: Option<PathBuf>,
    skip_js_check: bool,
    baseline: Option<PathBuf>,
    candidate: Option<PathBuf>,
    max_wall_pct: Option<f64>,
    max_rss_pct: Option<f64>,
    min_wall_ms: Option<f64>,
    allow_superlinear: bool,
}

fn parse_args(args: &[String]) -> Result<BenchArgs, String> {
    let mut parsed = BenchArgs::default();
    let mut argument_index = 0;
    while argument_index < args.len() {
        let flag = args[argument_index].as_str();
        let read_argument_value =
            |argument_index: &mut usize, name: &str| -> Result<String, String> {
                *argument_index += 1;
                args.get(*argument_index)
                    .cloned()
                    .ok_or_else(|| format!("missing value for `{name}`"))
            };
        match flag {
            "--omega" => {
                parsed.omega = Some(PathBuf::from(read_argument_value(
                    &mut argument_index,
                    flag,
                )?))
            }
            "--out-dir" => {
                parsed.out_dir = Some(PathBuf::from(read_argument_value(
                    &mut argument_index,
                    flag,
                )?))
            }
            "--out" => parsed.out_file = Some(read_argument_value(&mut argument_index, flag)?),
            "--mode" => {
                let mode = read_argument_value(&mut argument_index, flag)?;
                if mode != "check" && mode != "build" {
                    return Err(format!(
                        "invalid --mode `{mode}` (expected `check` or `build`)"
                    ));
                }
                parsed.mode = Some(mode);
            }
            "--runs" => {
                parsed.runs = Some(parse_range(
                    &read_argument_value(&mut argument_index, flag)?,
                    flag,
                    1,
                    15,
                )?)
            }
            "--runtime-runs" => {
                parsed.runtime_runs = Some(parse_range(
                    &read_argument_value(&mut argument_index, flag)?,
                    flag,
                    1,
                    15,
                )?)
            }
            "--warmup" => {
                parsed.warmup = Some(parse_range(
                    &read_argument_value(&mut argument_index, flag)?,
                    flag,
                    0,
                    5,
                )?)
            }
            "--stage-runs" => {
                parsed.stage_runs = Some(parse_range(
                    &read_argument_value(&mut argument_index, flag)?,
                    flag,
                    1,
                    15,
                )?)
            }
            "--only" => parsed.only = Some(read_argument_value(&mut argument_index, flag)?),
            "--target" => parsed.target = Some(read_argument_value(&mut argument_index, flag)?),
            "--iters" => {
                parsed.iters = Some(parse_range(
                    &read_argument_value(&mut argument_index, flag)?,
                    flag,
                    1,
                    u64::MAX,
                )?)
            }
            "--timeout-ms" => {
                parsed.timeout_ms = Some(parse_range(
                    &read_argument_value(&mut argument_index, flag)?,
                    flag,
                    1_000,
                    3_600_000,
                )?)
            }
            "--rust-lexer" => {
                parsed.rust_lexer = Some(PathBuf::from(read_argument_value(
                    &mut argument_index,
                    flag,
                )?))
            }
            "--build-rust-lexer" => parsed.build_rust_lexer = true,
            "--skip-verify" => parsed.skip_verify = true,
            "--skip-rust-lexer" => parsed.skip_rust_lexer = true,
            "--skip-kernel-build" => parsed.skip_kernel_build = true,
            "--skip-pillars" => parsed.skip_pillars = true,
            "--data-file" => {
                parsed.data_file = Some(PathBuf::from(read_argument_value(
                    &mut argument_index,
                    flag,
                )?))
            }
            "--compile-tsv" => {
                parsed.compile_tsv = Some(PathBuf::from(read_argument_value(
                    &mut argument_index,
                    flag,
                )?))
            }
            "--runtime-tsv" => {
                parsed.runtime_tsv = Some(PathBuf::from(read_argument_value(
                    &mut argument_index,
                    flag,
                )?))
            }
            "--build-wall-s" => {
                parsed.build_wall_s = Some(read_argument_value(&mut argument_index, flag)?)
            }
            "--revision" => parsed.revision = Some(read_argument_value(&mut argument_index, flag)?),
            "--date" => parsed.date = Some(read_argument_value(&mut argument_index, flag)?),
            "--profile" => parsed.profile = Some(read_argument_value(&mut argument_index, flag)?),
            "--profile-name" => {
                parsed.profile_name = Some(read_argument_value(&mut argument_index, flag)?)
            }
            "--app-json" => parsed.app_jsons.push(PathBuf::from(read_argument_value(
                &mut argument_index,
                flag,
            )?)),
            "--replace-apps" => parsed.replace_apps = true,
            "--app-dir" => {
                let raw = read_argument_value(&mut argument_index, flag)?;
                let (id, path) = raw
                    .split_once('=')
                    .ok_or_else(|| format!("--app-dir expects `<id>=<path>`, got `{raw}`"))?;
                if id.is_empty() || path.is_empty() {
                    return Err(format!(
                        "--app-dir expects non-empty `<id>=<path>`, got `{raw}`"
                    ));
                }
                parsed.app_dirs.insert(id.to_owned(), PathBuf::from(path));
            }
            "--use-local-head" => parsed.use_local_head = true,
            "--list" => parsed.list_only = true,
            "--data-dir" => {
                parsed.data_dir = Some(PathBuf::from(read_argument_value(
                    &mut argument_index,
                    flag,
                )?))
            }
            "--skip-js-check" => parsed.skip_js_check = true,
            "--baseline" => {
                parsed.baseline = Some(PathBuf::from(read_argument_value(
                    &mut argument_index,
                    flag,
                )?))
            }
            "--candidate" => {
                parsed.candidate = Some(PathBuf::from(read_argument_value(
                    &mut argument_index,
                    flag,
                )?))
            }
            "--max-wall-pct" => {
                parsed.max_wall_pct = Some(parse_non_neg_f64(
                    &read_argument_value(&mut argument_index, flag)?,
                    flag,
                )?)
            }
            "--max-rss-pct" => {
                parsed.max_rss_pct = Some(parse_non_neg_f64(
                    &read_argument_value(&mut argument_index, flag)?,
                    flag,
                )?)
            }
            "--min-wall-ms" => {
                parsed.min_wall_ms = Some(parse_non_neg_f64(
                    &read_argument_value(&mut argument_index, flag)?,
                    flag,
                )?)
            }
            "--allow-superlinear" => parsed.allow_superlinear = true,
            other => return Err(format!("unknown flag `{other}`")),
        }
        argument_index += 1;
    }
    Ok(parsed)
}

fn parse_range(raw: &str, flag: &str, minimum: u64, maximum: u64) -> Result<u64, String> {
    let value = raw
        .parse::<u64>()
        .map_err(|_| format!("{flag}: `{raw}` is not a non-negative integer"))?;
    if value < minimum || value > maximum {
        return Err(format!(
            "{flag}: `{value}` is outside allowed range {minimum}..={maximum}"
        ));
    }
    Ok(value)
}

fn parse_non_neg_f64(raw: &str, flag: &str) -> Result<f64, String> {
    let value = raw
        .parse::<f64>()
        .map_err(|_| format!("{flag}: `{raw}` is not a finite non-negative number"))?;
    if !value.is_finite() || value < 0.0 {
        return Err(format!("{flag}: `{value}` must be finite and >= 0"));
    }
    Ok(value)
}

pub fn run(args: &[String]) -> Result<(), u8> {
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        println!("{}", usage());
        return Ok(());
    }
    let subcommand = args[0].as_str();
    let root = repo_root()?;
    if subcommand == "roll" {
        let only = match args.get(1).map(String::as_str) {
            Some("--only") => args.get(2).map(String::as_str),
            Some(pos) if !pos.starts_with('-') => Some(pos),
            _ => None,
        };
        return bench_apps::roll_pins(&root, only).map_err(|e| {
            eprintln!("xtask bench roll: {e}");
            1u8
        });
    }
    let bench_args = parse_args(&args[1..]).map_err(|e| {
        eprintln!("xtask bench {subcommand}: {e}\n\n{}", usage());
        2u8
    })?;
    let command_result = match subcommand {
        "stats" => run_stats(&root, &bench_args),
        "suite" => run_suite(&root, &bench_args).map(|_| ()),
        "apps" => run_apps(&root, &bench_args).map(|_| ()),
        "pillars" => run_pillars(&root, &bench_args).map(|_| ()),
        "runtime" => run_runtime(&root, &bench_args).map(|_| ()),
        "diff" => run_bench_diff(&root, &bench_args, "diff"),
        "runtime-diff" => run_bench_diff(&root, &bench_args, "runtime-diff"),
        "gate" => run_gate(&root, &bench_args),
        "collect" => run_collect(&root, &bench_args),
        "all" => run_all(&root, &bench_args),
        "validate" => run_validate(&root, &bench_args),
        other => {
            eprintln!("xtask bench: unknown subcommand `{other}`\n\n{}", usage());
            return Err(2);
        }
    };
    command_result.map_err(|e| {
        eprintln!("xtask bench {subcommand}: {e}");
        1
    })
}

fn exe_suffix() -> &'static str {
    if cfg!(windows) { ".exe" } else { "" }
}

fn resolve_path(root: &Path, raw: &Path) -> PathBuf {
    if raw.is_absolute() {
        raw.to_path_buf()
    } else {
        root.join(raw)
    }
}

fn resolve_omega(root: &Path, explicit: Option<&Path>) -> Result<PathBuf, String> {
    let candidate = match explicit {
        Some(p) => resolve_path(root, p),
        None => root
            .join("target/release")
            .join(format!("omega{}", exe_suffix())),
    };
    if !candidate.is_file() {
        return Err(format!(
            "omega binary not found at `{}` (build it with `mbx build --release -p omega` or pass `--omega <path>`)",
            candidate.display()
        ));
    }
    candidate
        .canonicalize()
        .map_err(|e| format!("canonicalize {}: {e}", candidate.display()))
}

fn discover_rust_lexer(root: &Path, explicit: Option<&Path>) -> Option<PathBuf> {
    if let Some(p) = explicit {
        let resolved = resolve_path(root, p);
        return resolved.is_file().then_some(resolved);
    }
    let mut search_dirs = vec![root.join("target/release/deps")];
    if let Ok(build_rd) = fs::read_dir(root.join("target/release/build/source-compiler")) {
        for ent in build_rd.flatten() {
            let out = ent.path().join("out");
            if out.is_dir() {
                search_dirs.push(out);
            }
        }
    }
    let mut best: Option<(std::time::SystemTime, PathBuf)> = None;
    for dir in search_dirs {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if !path.is_file() {
                continue;
            }
            let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
                continue;
            };
            if !name.starts_with("lexing_lexer_timing-") {
                continue;
            }
            if name.ends_with(".d")
                || name.ends_with(".pdb")
                || name.ends_with(".rlib")
                || name.ends_with(".rmeta")
            {
                continue;
            }
            if cfg!(windows) && !name.ends_with(".exe") {
                continue;
            }
            let mtime = entry
                .metadata()
                .ok()
                .and_then(|m| m.modified().ok())
                .unwrap_or(std::time::UNIX_EPOCH);
            if best.as_ref().is_none_or(|(prev, _)| mtime > *prev) {
                best = Some((mtime, path));
            }
        }
    }
    best.map(|(_, p)| p)
}

fn ensure_rust_lexer(
    root: &Path,
    explicit: Option<&Path>,
    build_if_missing: bool,
) -> Result<Option<PathBuf>, String> {
    if let Some(found) = discover_rust_lexer(root, explicit) {
        return Ok(Some(found));
    }
    if !build_if_missing {
        return Ok(None);
    }
    let status = Command::new("mbx")
        .current_dir(root)
        .stdin(Stdio::null())
        .args([
            "bench",
            "-p",
            "source-compiler",
            "--features",
            "test-support",
            "--bench",
            "lexing_lexer_timing",
            "--no-run",
        ])
        .status()
        .map_err(|e| format!("failed to launch `mbx bench` for lexing_lexer_timing: {e}"))?;
    if !status.success() {
        return Err(format!(
            "`mbx bench` failed building lexing_lexer_timing (status {status})"
        ));
    }
    Ok(discover_rust_lexer(root, None))
}

fn mount_spec(host: &Path, logical: &str) -> String {
    format!("{}::{logical}", host.display())
}

fn run_status(cmd: &mut Command, label: &str) -> Result<(), String> {
    let status = cmd
        .stdin(Stdio::null())
        .status()
        .map_err(|e| format!("failed to spawn {label}: {e}"))?;
    if !status.success() {
        return Err(format!("{label} exited with {status}"));
    }
    Ok(())
}

fn host_artifact_store_base() -> Option<PathBuf> {
    #[cfg(target_os = "windows")]
    {
        std::env::var_os("LOCALAPPDATA")
            .map(PathBuf::from)
            .filter(|path| path.is_absolute())
    }
    #[cfg(target_os = "macos")]
    {
        std::env::var_os("HOME")
            .map(PathBuf::from)
            .filter(|path| path.is_absolute())
            .map(|home| home.join("Library").join("Caches"))
    }
    #[cfg(all(unix, not(target_os = "macos")))]
    {
        if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME") {
            let path = PathBuf::from(xdg);
            if path.is_absolute() {
                return Some(path);
            }
        }
        std::env::var_os("HOME")
            .map(PathBuf::from)
            .filter(|path| path.is_absolute())
            .map(|home| home.join(".cache"))
    }
    #[cfg(all(not(unix), not(target_os = "windows")))]
    {
        None
    }
}

fn run_stats(root: &Path, args: &BenchArgs) -> Result<(), String> {
    let source = args.only.as_deref().ok_or("expected --only <root.omg>")?;
    let omega = resolve_omega(root, args.omega.as_deref())?;
    let output = args
        .out_dir
        .as_deref()
        .unwrap_or(Path::new("build/bench-out"));
    for run in 1..=args.runs.unwrap_or(1) {
        let mut command = Command::new(&omega);
        command
            .current_dir(root)
            .args(["build", "--stats", "--build-dir"])
            .arg(output.join(format!("stats-{run}")));
        if let Some(target) = &args.target {
            command.arg("--target").arg(target);
        }
        eprintln!("bench stats run {run} for {source}");
        run_status(
            command.arg(resolve_path(root, Path::new(source))),
            "omega build --stats",
        )?;
    }
    Ok(())
}

fn run_suite(root: &Path, args: &BenchArgs) -> Result<PathBuf, String> {
    let omega = resolve_omega(root, args.omega.as_deref())?;
    let out_dir = resolve_path(
        root,
        args.out_dir
            .as_deref()
            .unwrap_or_else(|| Path::new("build/bench-out")),
    );
    fs::create_dir_all(&out_dir)
        .map_err(|e| format!("create output dir {}: {e}", out_dir.display()))?;
    let out_dir_abs = out_dir
        .canonicalize()
        .map_err(|e| format!("canonicalize {}: {e}", out_dir.display()))?;

    let mode = args.mode.as_deref().unwrap_or("build");
    let runs = args.runs.unwrap_or(3);
    let timeout = args.timeout_ms.unwrap_or(300_000).to_string();
    let tsv_name = args
        .out_file
        .clone()
        .unwrap_or_else(|| format!("suite_{mode}.tsv"));
    let tsv_logical = format!("/out/{tsv_name}");
    let tsv_host = out_dir_abs.join(&tsv_name);

    let workloads = root
        .join("tools/bench/workloads")
        .canonicalize()
        .map_err(|e| format!("missing tools/bench/workloads: {e}"))?;

    let mut cmd = Command::new(&omega);
    cmd.current_dir(root)
        .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
        .args([
            "run",
            "--psi-work-budget",
            PSI_WORK_BUDGET,
            "--run-directories-readonly",
            &mount_spec(&workloads, "/workloads"),
            "--run-directories-readwrite",
            &mount_spec(&out_dir_abs, "/out"),
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/tools/omega",
            omega.to_str().ok_or("non-UTF-8 omega path")?,
            "--run-program-read",
            "workloads",
            "--run-program-read",
            "out/generated",
            "--run-program-timeout",
            &timeout,
        ]);
    if let Some(store_base) = host_artifact_store_base()
        && fs::create_dir_all(&store_base).is_ok()
    {
        cmd.arg("--run-program-artifact-store").arg(store_base);
    }
    cmd.arg(root.join("tools/bench/build.omg")).args([
        "--",
        "run",
        "--mode",
        mode,
        "--runs",
        &runs.to_string(),
        "--out",
        &tsv_logical,
    ]);
    if let Some(w) = args.warmup {
        cmd.args(["--warmup", &w.to_string()]);
    }
    if let Some(sr) = args.stage_runs {
        cmd.args(["--stage-runs", &sr.to_string()]);
    }
    if let Some(only) = &args.only {
        cmd.args(["--only", only]);
    }
    if let Some(target) = &args.target {
        cmd.args(["--target", target]);
    }

    run_status(&mut cmd, "tools/bench suite/v1")?;
    Ok(tsv_host)
}

fn run_apps(root: &Path, args: &BenchArgs) -> Result<PathBuf, String> {
    let out_dir = resolve_path(
        root,
        args.out_dir
            .as_deref()
            .unwrap_or_else(|| Path::new("build/bench-out")),
    );
    let omega = if args.list_only {
        PathBuf::new()
    } else {
        resolve_omega(root, args.omega.as_deref())?
    };
    let opts = bench_apps::AppsRunOptions {
        omega: &omega,
        out_dir: &out_dir,
        out_file: args.out_file.as_deref(),
        mode: args.mode.as_deref().unwrap_or("build"),
        runs: args.runs.unwrap_or(3),
        warmup: args.warmup,
        stage_runs: args.stage_runs,
        only: args.only.as_deref(),
        target: args.target.as_deref(),
        list_only: args.list_only,
        use_local_head: args.use_local_head,
        app_dirs: &args.app_dirs,
    };
    bench_apps::run_apps(root, &opts)
}

fn run_runtime(root: &Path, args: &BenchArgs) -> Result<PathBuf, String> {
    let omega = resolve_omega(root, args.omega.as_deref())?;
    let out_dir = resolve_path(
        root,
        args.out_dir
            .as_deref()
            .unwrap_or_else(|| Path::new("build/bench-out")),
    );
    let bins_dir = out_dir.join("bins");
    fs::create_dir_all(&bins_dir)
        .map_err(|e| format!("create bins dir {}: {e}", bins_dir.display()))?;
    let out_dir_abs = out_dir
        .canonicalize()
        .map_err(|e| format!("canonicalize {}: {e}", out_dir.display()))?;
    let bins_abs = out_dir_abs.join("bins");

    let selected_kernels: Vec<&str> = match &args.only {
        Some(name) => {
            if !RUNTIME_KERNELS.contains(&name.as_str()) {
                return Err(format!(
                    "unknown runtime kernel `{name}` (expected one of: {})",
                    RUNTIME_KERNELS.join(", ")
                ));
            }
            vec![name.as_str()]
        }
        None => RUNTIME_KERNELS.to_vec(),
    };

    let exe_name = format!("omega-program{}", exe_suffix());
    if !args.skip_kernel_build {
        for kernel in &selected_kernels {
            let build_dir = out_dir_abs.join(format!("build_{kernel}"));
            let manifest = root.join(format!("tools/bench/runtime/{kernel}/build.omg"));
            let mut build_cmd = Command::new(&omega);
            build_cmd
                .current_dir(root)
                .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
                .args(["build", "--build-dir"])
                .arg(&build_dir)
                .arg(&manifest);
            run_status(&mut build_cmd, &format!("omega build runtime/{kernel}"))?;
            let built_kernel_binary = build_dir.join(&exe_name);
            let staged_kernel_binary =
                bins_abs.join(format!("bench_runtime_{kernel}{}", exe_suffix()));
            fs::copy(&built_kernel_binary, &staged_kernel_binary).map_err(|e| {
                format!(
                    "copy {} -> {}: {e}",
                    built_kernel_binary.display(),
                    staged_kernel_binary.display()
                )
            })?;
        }
    }

    let staged_rust_lexer = if args.skip_rust_lexer {
        None
    } else if let Some(rust_lexer_binary) =
        ensure_rust_lexer(root, args.rust_lexer.as_deref(), args.build_rust_lexer)?
    {
        let staged_lexer_path = bins_abs.join(format!("rust_lexer{}", exe_suffix()));
        fs::copy(&rust_lexer_binary, &staged_lexer_path).map_err(|e| {
            format!(
                "copy rust_lexer {} -> {}: {e}",
                rust_lexer_binary.display(),
                staged_lexer_path.display()
            )
        })?;
        Some(staged_lexer_path)
    } else {
        eprintln!(
            "xtask bench runtime: note: Rust Psi 00 comparator (`lexing_lexer_timing`) not rust_lexer_binary; pass `--build-rust-lexer` or `--rust-lexer <path>` for head-to-head parity"
        );
        None
    };

    let runs = args.runtime_runs.or(args.runs).unwrap_or(5);
    let timeout = args.timeout_ms.unwrap_or(180_000).to_string();
    let tsv_name = args
        .out_file
        .clone()
        .unwrap_or_else(|| "runtime.tsv".to_owned());
    let tsv_logical = format!("/out/{tsv_name}");
    let tsv_host = out_dir_abs.join(&tsv_name);

    let workloads = root
        .join("tools/bench/workloads")
        .canonicalize()
        .map_err(|e| format!("missing tools/bench/workloads: {e}"))?;
    let runtime_dir = root
        .join("tools/bench/runtime")
        .canonicalize()
        .map_err(|e| format!("missing tools/bench/runtime: {e}"))?;
    let corpus_dir = root
        .join("tools/bench/runtime/corpus")
        .canonicalize()
        .map_err(|e| format!("missing tools/bench/runtime/corpus: {e}"))?;

    // Verify `omega_lexer` native/Psi agreement directly on the host so the nested
    // ProgramLaunch sandbox never has to stage the full self-host compiler tree.
    let mut omega_lexer_verified = false;
    if !args.skip_verify && selected_kernels.contains(&"omega_lexer") {
        let lex_bin = bins_abs.join(format!("bench_runtime_omega_lexer{}", exe_suffix()));
        if !lex_bin.is_file() {
            return Err(format!(
                "missing kernel binary `{}` (omit --skip-kernel-build to build it)",
                lex_bin.display()
            ));
        }
        verify_omega_lexer_on_host(root, &omega, &corpus_dir, &lex_bin)?;
        omega_lexer_verified = true;
    }

    let mut cmd = Command::new(&omega);
    cmd.current_dir(root)
        .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
        .args([
            "run",
            "--psi-work-budget",
            PSI_WORK_BUDGET,
            "--run-directories-readonly",
            &mount_spec(&workloads, "/workloads"),
            "--run-directories-readonly",
            &mount_spec(&runtime_dir, "/tools/bench/runtime"),
            "--run-directories-readonly",
            &mount_spec(&corpus_dir, "/corpus"),
            "--run-directories-readwrite",
            &mount_spec(&out_dir_abs, "/out"),
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/tools/omega",
            omega.to_str().ok_or("non-UTF-8 omega path")?,
            "--run-program-read",
            "corpus",
            "--run-program-read",
            "tools/bench/runtime",
            "--run-program-timeout",
            &timeout,
        ]);

    if let Some(rust_bin) = &staged_rust_lexer {
        cmd.args([
            "--run-program",
            "/tools/rust_lexer",
            rust_bin.to_str().ok_or("non-UTF-8 rust_lexer path")?,
            "--run-program-read",
            "corpus",
            "--run-program-timeout",
            "120000",
        ]);
    }

    for kernel in &selected_kernels {
        let bin_path = bins_abs.join(format!("bench_runtime_{kernel}{}", exe_suffix()));
        if !bin_path.is_file() {
            return Err(format!(
                "missing kernel binary `{}` (omit --skip-kernel-build to build it)",
                bin_path.display()
            ));
        }
        cmd.args([
            "--run-program",
            &format!("/kernels/{kernel}"),
            bin_path.to_str().ok_or("non-UTF-8 kernel binary path")?,
        ]);
        if *kernel == "omega_lexer" {
            cmd.args(["--run-program-read", "corpus"]);
        }
        cmd.args(["--run-program-timeout", "120000"]);
    }

    cmd.arg(root.join("tools/bench/build.omg")).args([
        "--",
        "runtime",
        "--runs",
        &runs.to_string(),
        "--out",
        &tsv_logical,
    ]);
    if let Some(w) = args.warmup {
        cmd.args(["--warmup", &w.to_string()]);
    }
    if let Some(iters) = args.iters {
        cmd.args(["--iters", &iters.to_string()]);
    }
    if let Some(only) = &args.only {
        cmd.args(["--only", only]);
    }
    if args.skip_verify {
        cmd.arg("--skip-verify");
    }
    if omega_lexer_verified {
        cmd.arg("--omega-lexer-verified");
    }
    if args.skip_rust_lexer {
        cmd.arg("--skip-rust-lexer");
    }

    run_status(&mut cmd, "tools/bench runtime/v1")?;
    Ok(tsv_host)
}

fn verify_omega_lexer_on_host(
    root: &Path,
    omega: &Path,
    corpus_dir: &Path,
    native_bin: &Path,
) -> Result<(), String> {
    let manifest = root.join("tools/bench/runtime/omega_lexer/build.omg");
    let psi_out = Command::new(omega)
        .current_dir(root)
        .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
        .stdin(Stdio::null())
        .args([
            "run",
            "--psi-work-budget",
            PSI_WORK_BUDGET,
            "--run-directories-readonly",
            &mount_spec(corpus_dir, "/corpus"),
        ])
        .arg(&manifest)
        .args(["--", "1", "/corpus/compiler_snapshot/build.omg"])
        .output()
        .map_err(|e| format!("spawn omega run for omega_lexer verify: {e}"))?;
    if !psi_out.status.success() {
        let err = String::from_utf8_lossy(&psi_out.stderr);
        return Err(format!(
            "omega_lexer Psi verification failed ({}):\n{}",
            psi_out.status,
            err.lines().take(12).collect::<Vec<_>>().join("\n")
        ));
    }
    let nat_out = Command::new(native_bin)
        .current_dir(root)
        .stdin(Stdio::null())
        .args([
            "1",
            "tools/bench/runtime/corpus/compiler_snapshot/build.omg",
        ])
        .output()
        .map_err(|e| format!("spawn native omega_lexer verify: {e}"))?;
    if !nat_out.status.success() {
        return Err(format!(
            "omega_lexer native verification failed ({})",
            nat_out.status
        ));
    }
    let psi_res = String::from_utf8_lossy(&psi_out.stdout)
        .lines()
        .find(|l| l.starts_with("RESULT "))
        .map(str::trim)
        .map(str::to_owned)
        .ok_or("omega_lexer Psi output missing RESULT line")?;
    let nat_res = String::from_utf8_lossy(&nat_out.stdout)
        .lines()
        .find(|l| l.starts_with("RESULT "))
        .map(str::trim)
        .map(str::to_owned)
        .ok_or("omega_lexer native output missing RESULT line")?;
    if psi_res != nat_res {
        return Err(format!(
            "omega_lexer native/Psi RESULT mismatch:\n  psi:    {psi_res}\n  native: {nat_res}"
        ));
    }
    Ok(())
}

fn run_bench_diff(root: &Path, args: &BenchArgs, subcmd: &str) -> Result<(), String> {
    let omega = resolve_omega(root, args.omega.as_deref())?;
    let base_raw = args
        .baseline
        .as_deref()
        .ok_or_else(|| format!("{subcmd} requires --baseline <tsv>"))?;
    let cand_raw = args
        .candidate
        .as_deref()
        .ok_or_else(|| format!("{subcmd} requires --candidate <tsv>"))?;

    let base_abs = resolve_path(root, base_raw)
        .canonicalize()
        .map_err(|e| format!("baseline {}: {e}", base_raw.display()))?;
    let cand_abs = resolve_path(root, cand_raw)
        .canonicalize()
        .map_err(|e| format!("candidate {}: {e}", cand_raw.display()))?;
    let base_dir = base_abs.parent().ok_or("baseline has no parent dir")?;
    let cand_dir = cand_abs.parent().ok_or("candidate has no parent dir")?;
    let base_name = base_abs
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or("non-UTF-8 baseline filename")?;
    let cand_name = cand_abs
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or("non-UTF-8 candidate filename")?;

    let mut cmd = Command::new(&omega);
    cmd.current_dir(root)
        .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
        .args([
            "run",
            "--psi-work-budget",
            PSI_WORK_BUDGET,
            "--run-directories-readonly",
            &mount_spec(base_dir, "/base"),
            "--run-directories-readonly",
            &mount_spec(cand_dir, "/cand"),
        ])
        .arg(root.join("tools/bench/build.omg"))
        .args([
            "--",
            subcmd,
            &format!("/base/{base_name}"),
            &format!("/cand/{cand_name}"),
        ]);
    run_status(&mut cmd, &format!("tools/bench {subcmd}"))
}

fn run_gate(root: &Path, args: &BenchArgs) -> Result<(), String> {
    let baseline_path = resolve_path(
        root,
        args.baseline
            .as_deref()
            .ok_or("gate requires --baseline <tsv-or-host-json>")?,
    );
    let profile = args.profile.as_deref().unwrap_or("omega-in-rust");
    let baseline = bench_gate::load_metrics(&baseline_path, profile)?;

    let candidate_path = match &args.candidate {
        Some(path) => resolve_path(root, path),
        None => run_suite(root, args)?,
    };
    let candidate = bench_gate::load_metrics(&candidate_path, profile)?;

    let defaults = bench_gate::GateConfig::default();
    let cfg = bench_gate::GateConfig {
        max_wall_pct: args.max_wall_pct.unwrap_or(defaults.max_wall_pct),
        max_rss_pct: args.max_rss_pct.unwrap_or(defaults.max_rss_pct),
        min_wall_ms: args.min_wall_ms.unwrap_or(defaults.min_wall_ms),
        check_scaling: !args.allow_superlinear,
        max_scaling_ratio: defaults.max_scaling_ratio,
        only: args.only.clone(),
    };
    let report = bench_gate::evaluate_gate(&baseline, &candidate, &cfg)?;
    print!("{}", report.table);
    if report.failures.is_empty() {
        println!(
            "bench gate: PASS ({} workload(s) within +{:.1}% wall, +{:.1}% RSS)",
            report.compared_count, cfg.max_wall_pct, cfg.max_rss_pct
        );
        Ok(())
    } else {
        for f in &report.failures {
            eprintln!("bench gate: FAIL: {f}");
        }
        Err(format!(
            "{} regression(s) exceeded gate ceilings",
            report.failures.len()
        ))
    }
}

fn run_collect(root: &Path, args: &BenchArgs) -> Result<(), String> {
    let omega = resolve_omega(root, args.omega.as_deref())?;
    let data_file = resolve_path(
        root,
        args.data_file
            .as_deref()
            .ok_or("collect requires --data-file <path>")?,
    );
    let compile_tsv = resolve_path(
        root,
        args.compile_tsv
            .as_deref()
            .ok_or("collect requires --compile-tsv <path>")?,
    );
    let runtime_tsv = resolve_path(
        root,
        args.runtime_tsv
            .as_deref()
            .ok_or("collect requires --runtime-tsv <path>")?,
    );
    let build_wall_s = args
        .build_wall_s
        .as_deref()
        .ok_or("collect requires --build-wall-s <sec>")?;

    let data_abs = data_file
        .canonicalize()
        .map_err(|e| format!("data file {}: {e}", data_file.display()))?;
    let data_dir = data_abs.parent().ok_or("data file has no parent dir")?;
    let data_name = data_abs
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or("non-UTF-8 data file name")?;

    let compile_abs = compile_tsv
        .canonicalize()
        .map_err(|e| format!("compile TSV {}: {e}", compile_tsv.display()))?;
    let compile_dir = compile_abs
        .parent()
        .ok_or("compile TSV has no parent dir")?;
    let compile_name = compile_abs
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or("non-UTF-8 compile TSV name")?;

    let runtime_abs = runtime_tsv
        .canonicalize()
        .map_err(|e| format!("runtime TSV {}: {e}", runtime_tsv.display()))?;
    let runtime_dir = runtime_abs
        .parent()
        .ok_or("runtime TSV has no parent dir")?;
    let runtime_name = runtime_abs
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or("non-UTF-8 runtime TSV name")?;

    let revision = match &args.revision {
        Some(r) => r.clone(),
        None => git(root, &["rev-parse", "--short=11", "HEAD"])?
            .trim()
            .to_owned(),
    };
    let date = match &args.date {
        Some(d) => d.clone(),
        None => git(root, &["show", "-s", "--format=%cs", "HEAD"])?
            .trim()
            .to_owned(),
    };

    // Hash binaries natively in Rust (~0.1s vs ~31s in interpreted Psi).
    let omega_sha = digest(&omega)?;
    let rust_sha = discover_rust_lexer(root, args.rust_lexer.as_deref())
        .map(|p| digest(&p))
        .transpose()?;

    let mut cmd = Command::new(&omega);
    cmd.current_dir(root)
        .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
        .args([
            "run",
            "--psi-work-budget",
            PSI_WORK_BUDGET,
            "--run-allow",
            "ProgramLaunch",
            "--run-directories-readonly",
            &mount_spec(compile_dir, "/compile"),
            "--run-directories-readonly",
            &mount_spec(runtime_dir, "/runtime"),
            "--run-directories-readwrite",
            &mount_spec(data_dir, "/data"),
        ]);

    let mut app_logical_paths = Vec::new();
    for (idx, app_path) in args.app_jsons.iter().enumerate() {
        let abs = resolve_path(root, app_path)
            .canonicalize()
            .map_err(|e| format!("app JSON {}: {e}", app_path.display()))?;
        let parent = abs.parent().ok_or("app JSON has no parent dir")?;
        let fname = abs
            .file_name()
            .and_then(|n| n.to_str())
            .ok_or("non-UTF-8 app JSON file name")?;
        let mount = format!("/app_{idx}");
        cmd.args(["--run-directories-readonly", &mount_spec(parent, &mount)]);
        app_logical_paths.push(format!("{mount}/{fname}"));
    }

    cmd.arg(root.join("tools/bench/build.omg")).args([
        "--",
        "collect-dashboard",
        "--data-file",
        &format!("/data/{data_name}"),
        "--revision",
        &revision,
        "--date",
        &date,
        "--build-wall-s",
        build_wall_s,
        "--compile-tsv",
        &format!("/compile/{compile_name}"),
        "--runtime-tsv",
        &format!("/runtime/{runtime_name}"),
        "--omega-sha256",
        &omega_sha,
    ]);

    if let Some(rsha) = &rust_sha {
        cmd.args(["--rust-lexer-sha256", rsha]);
    }
    if let Some(p) = &args.profile {
        cmd.args(["--profile", p]);
    }
    if let Some(pn) = &args.profile_name {
        cmd.args(["--profile-name", pn]);
    }
    for lp in &app_logical_paths {
        cmd.args(["--app-json", lp]);
    }
    if args.replace_apps {
        cmd.arg("--replace-apps");
    }

    run_status(&mut cmd, "tools/bench collect-dashboard")?;

    stamp_pillar_revisions(&data_abs, root, &args.app_jsons)?;

    // Validate the updated JSON immediately so broken output never slips through.
    validate_host_json(&data_abs)?;
    println!("Validated {}", data_abs.display());
    Ok(())
}

fn stamp_pillar_revisions(
    data_abs: &Path,
    root: &Path,
    app_jsons: &[PathBuf],
) -> Result<(), String> {
    if app_jsons.is_empty() {
        return Ok(());
    }
    let mut revs: BTreeMap<String, String> = BTreeMap::new();
    for p in app_jsons {
        let abs = resolve_path(root, p);
        if let Ok(raw) = fs::read_to_string(&abs)
            && let Ok(val) = serde_json::from_str::<Value>(&raw)
            && let (Some(id), Some(rev)) = (
                val.get("id").and_then(Value::as_str),
                val.get("revision").and_then(Value::as_str),
            )
            && !rev.is_empty()
        {
            revs.insert(id.to_owned(), rev.to_owned());
        }
    }
    if revs.is_empty() {
        return Ok(());
    }

    let raw = fs::read_to_string(data_abs)
        .map_err(|e| format!("read {} for revision stamp: {e}", data_abs.display()))?;
    let mut doc: Value = serde_json::from_str(&raw)
        .map_err(|e| format!("parse {} for revision stamp: {e}", data_abs.display()))?;

    if let Some(history) = doc.get_mut("history").and_then(Value::as_array_mut)
        && let Some(last) = history.last_mut().and_then(Value::as_object_mut)
    {
        let mut rev_map = serde_json::Map::new();
        for (id, rev) in &revs {
            rev_map.insert(id.clone(), Value::String(rev.clone()));
            if let Some(apps_obj) = last.get_mut("apps").and_then(Value::as_object_mut)
                && let Some(app_entry) = apps_obj.get_mut(id).and_then(Value::as_object_mut)
            {
                app_entry.insert("revision".to_owned(), Value::String(rev.clone()));
            }
        }
        last.insert("app_revisions".to_owned(), Value::Object(rev_map));
    }

    let formatted = serde_json::to_string_pretty(&doc)
        .map_err(|e| format!("serialize {} after revision stamp: {e}", data_abs.display()))?;
    fs::write(data_abs, format!("{formatted}\n"))
        .map_err(|e| format!("write {}: {e}", data_abs.display()))?;
    Ok(())
}

fn run_pillars(root: &Path, args: &BenchArgs) -> Result<Vec<PathBuf>, String> {
    let out_dir = resolve_path(
        root,
        args.out_dir
            .as_deref()
            .unwrap_or_else(|| Path::new("build/bench-out")),
    );
    fs::create_dir_all(&out_dir)
        .map_err(|e| format!("create output dir {}: {e}", out_dir.display()))?;
    let out_dir_abs = out_dir
        .canonicalize()
        .map_err(|e| format!("canonicalize {}: {e}", out_dir.display()))?;
    let opts = bench_pillars::PillarsOptions {
        omega: args.omega.as_deref(),
        rust_lexer: args.rust_lexer.as_deref(),
        out_dir: &out_dir_abs,
        only: args.only.as_deref(),
        runs: args.runs.unwrap_or(3),
        use_local_head: args.use_local_head,
        app_dirs: &args.app_dirs,
    };
    bench_pillars::run_pillars(root, &opts)
}

fn run_all(root: &Path, args: &BenchArgs) -> Result<(), String> {
    let compile_tsv = run_suite(root, args)?;
    let runtime_tsv = run_runtime(root, args)?;
    let pillar_jsons = if args.skip_pillars {
        Vec::new()
    } else {
        run_pillars(root, args)?
    };
    if args.data_file.is_some() {
        let mut merged_app_jsons = pillar_jsons;
        merged_app_jsons.extend(args.app_jsons.iter().cloned());
        let mut collect_args = BenchArgs {
            omega: args.omega.clone(),
            rust_lexer: args.rust_lexer.clone(),
            data_file: args.data_file.clone(),
            compile_tsv: Some(compile_tsv),
            runtime_tsv: Some(runtime_tsv),
            build_wall_s: args.build_wall_s.clone(),
            revision: args.revision.clone(),
            date: args.date.clone(),
            profile: args.profile.clone(),
            profile_name: args.profile_name.clone(),
            app_jsons: merged_app_jsons,
            replace_apps: args.replace_apps,
            ..BenchArgs::default()
        };
        if collect_args.build_wall_s.is_none() {
            return Err("`all` with `--data-file` also requires `--build-wall-s <sec>`".to_owned());
        }
        // Prefer the staged rust_lexer if discovered in out-dir/bins.
        if collect_args.rust_lexer.is_none() {
            let out_dir = resolve_path(
                root,
                args.out_dir
                    .as_deref()
                    .unwrap_or_else(|| Path::new("build/bench-out")),
            );
            let staged = out_dir
                .join("bins")
                .join(format!("rust_lexer{}", exe_suffix()));
            if staged.is_file() {
                collect_args.rust_lexer = Some(staged);
            }
        }
        run_collect(root, &collect_args)?;
    }
    run_validate(root, args)
}

fn run_validate(root: &Path, args: &BenchArgs) -> Result<(), String> {
    let data_dir = resolve_path(
        root,
        args.data_dir
            .as_deref()
            .unwrap_or_else(|| Path::new("wiki/benchmarks/data")),
    );
    let count = validate_data_dir(&data_dir)?;
    println!(
        "Validated benchmark data directory {}: {count} host file(s) OK",
        data_dir.display()
    );

    if !args.skip_js_check {
        let js_path = root.join("wiki/benchmarks/benchmarks.js");
        if js_path.is_file() {
            check_dashboard_js(&js_path)?;
        }
    }
    Ok(())
}

fn check_dashboard_js(js_path: &Path) -> Result<(), String> {
    if let Ok(status) = Command::new("node")
        .args(["--check"])
        .arg(js_path)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .status()
    {
        if status.success() {
            println!("Validated {} (node --check)", js_path.display());
            return Ok(());
        }
        return Err(format!(
            "node --check {} failed ({status})",
            js_path.display()
        ));
    }
    if let Ok(status) = Command::new("deno")
        .args(["check"])
        .arg(js_path)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .status()
    {
        if status.success() {
            println!("Validated {} (deno check)", js_path.display());
            return Ok(());
        }
        return Err(format!(
            "deno check {} failed ({status})",
            js_path.display()
        ));
    }
    Ok(())
}

pub(crate) fn validate_data_dir(data_dir: &Path) -> Result<usize, String> {
    let index_path = data_dir.join("index.json");
    let index_text = fs::read_to_string(&index_path)
        .map_err(|e| format!("read {}: {e}", index_path.display()))?;
    let dashboard_index: Value = serde_json::from_str(&index_text)
        .map_err(|e| format!("parse {}: {e}", index_path.display()))?;
    let targets = dashboard_index
        .get("targets")
        .and_then(Value::as_array)
        .ok_or_else(|| format!("{}: missing `targets` array", index_path.display()))?;

    let mut seen_files = BTreeSet::new();
    let mut validated_host_count = 0usize;
    for target_entry in targets {
        let target_id = target_entry
            .get("id")
            .and_then(Value::as_str)
            .ok_or_else(|| format!("{}: target entry missing string `id`", index_path.display()))?;
        let machines = target_entry
            .get("machines")
            .and_then(Value::as_array)
            .ok_or_else(|| {
                format!(
                    "{}: target `{target_id}` missing `machines` array",
                    index_path.display()
                )
            })?;
        for machine_entry in machines {
            let machine_id = machine_entry
                .get("id")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    format!(
                        "{}: machine under `{target_id}` missing string `id`",
                        index_path.display()
                    )
                })?;
            let relative_host_path = machine_entry
                .get("file")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    format!(
                        "{}: machine `{target_id}/{machine_id}` missing string `file`",
                        index_path.display()
                    )
                })?;
            if !seen_files.insert(relative_host_path.to_owned()) {
                return Err(format!(
                    "{}: duplicate host data file `{relative_host_path}`",
                    index_path.display()
                ));
            }
            let host_path = data_dir.join(relative_host_path);
            let host_document = validate_host_json(&host_path)?;
            if host_document.get("target").and_then(Value::as_str) != Some(target_id) {
                return Err(format!(
                    "{}: `target` does not match index.json `{target_id}`",
                    host_path.display()
                ));
            }
            if host_document.get("machine_id").and_then(Value::as_str) != Some(machine_id) {
                return Err(format!(
                    "{}: `machine_id` does not match index.json `{machine_id}`",
                    host_path.display()
                ));
            }
            validated_host_count += 1;
        }
    }
    Ok(validated_host_count)
}

fn is_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

fn check_non_neg(field_value: &Value, field_context: &str) -> Result<(), String> {
    let number = field_value
        .as_f64()
        .ok_or_else(|| format!("{field_context}: expected number, got {field_value}"))?;
    if !number.is_finite() || number < 0.0 {
        return Err(format!(
            "{field_context}: expected finite non-negative number, got {number}"
        ));
    }
    Ok(())
}

pub(crate) fn validate_host_json(path: &Path) -> Result<Value, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    let doc: Value =
        serde_json::from_str(&raw).map_err(|e| format!("parse {}: {e}", path.display()))?;
    let label = path.display().to_string();

    for req in ["target", "machine_id", "revision", "date"] {
        let s = doc
            .get(req)
            .and_then(Value::as_str)
            .ok_or_else(|| format!("{label}: missing string field `{req}`"))?;
        if s.is_empty() {
            return Err(format!("{label}: `{req}` must be non-empty"));
        }
    }
    for sha_key in ["omega_sha256", "rust_lexer_sha256"] {
        if let Some(sha_val) = doc.get(sha_key)
            && !sha_val.is_null()
        {
            let s = sha_val
                .as_str()
                .ok_or_else(|| format!("{label}: `{sha_key}` must be a string"))?;
            if !is_hex64(s) {
                return Err(format!(
                    "{label}: `{sha_key}` must be 64 hex chars (got `{s}`)"
                ));
            }
        }
    }

    let profiles = doc
        .get("profiles")
        .and_then(Value::as_array)
        .ok_or_else(|| format!("{label}: missing `profiles` array"))?;
    if profiles.is_empty() {
        return Err(format!(
            "{label}: `profiles` must contain at least one profile"
        ));
    }

    for prof in profiles {
        let pid = prof
            .get("id")
            .and_then(Value::as_str)
            .ok_or_else(|| format!("{label}: profile missing string `id`"))?;
        if let Some(bw) = prof.get("build_wall_s")
            && !bw.is_null()
        {
            check_non_neg(bw, &format!("{label} profile `{pid}` build_wall_s"))?;
        }
        if let Some(cmp) = prof.get("compile").and_then(Value::as_object) {
            let passed = cmp
                .get("passed")
                .and_then(Value::as_u64)
                .ok_or_else(|| format!("{label} profile `{pid}`: compile.passed must be u64"))?;
            let total = cmp
                .get("total")
                .and_then(Value::as_u64)
                .ok_or_else(|| format!("{label} profile `{pid}`: compile.total must be u64"))?;
            if passed > total {
                return Err(format!(
                    "{label} profile `{pid}`: compile.passed ({passed}) > total ({total})"
                ));
            }
            let wls = cmp
                .get("workloads")
                .and_then(Value::as_array)
                .ok_or_else(|| format!("{label} profile `{pid}`: missing compile.workloads"))?;
            for w in wls {
                let wname = w.get("name").and_then(Value::as_str).unwrap_or("?");
                let status = w.get("status").and_then(Value::as_str).unwrap_or("");
                if status == "PASS" {
                    check_non_neg(
                        w.get("wall_ms").unwrap_or(&Value::Null),
                        &format!("{label} {pid}/{wname} wall_ms"),
                    )?;
                    if let Some(ov) = w.get("overhead_stages").and_then(Value::as_object) {
                        for (k, v) in ov {
                            check_non_neg(
                                v,
                                &format!("{label} {pid}/{wname} overhead_stages.{k}"),
                            )?;
                        }
                    }
                    if let Some(unacc) = w.get("unaccounted_ms") {
                        check_non_neg(unacc, &format!("{label} {pid}/{wname} unaccounted_ms"))?;
                    }
                    if let Some(sp) = w.get("wall_spread_pct") {
                        check_non_neg(sp, &format!("{label} {pid}/{wname} wall_spread_pct"))?;
                    }
                }
            }
        }
        if let Some(rt) = prof.get("runtime").and_then(Value::as_object) {
            let passed = rt
                .get("passed")
                .and_then(Value::as_u64)
                .ok_or_else(|| format!("{label} profile `{pid}`: runtime.passed must be u64"))?;
            let total = rt
                .get("total")
                .and_then(Value::as_u64)
                .ok_or_else(|| format!("{label} profile `{pid}`: runtime.total must be u64"))?;
            if passed > total {
                return Err(format!(
                    "{label} profile `{pid}`: runtime.passed ({passed}) > total ({total})"
                ));
            }
        }
    }

    let history = doc
        .get("history")
        .and_then(Value::as_array)
        .ok_or_else(|| format!("{label}: missing `history` array"))?;
    for (idx, pt) in history.iter().enumerate() {
        for req in ["date", "revision", "profile"] {
            if pt
                .get(req)
                .and_then(Value::as_str)
                .is_none_or(str::is_empty)
            {
                return Err(format!(
                    "{label}: history[{idx}] missing non-empty string `{req}`"
                ));
            }
        }
        for sha_key in ["omega_sha256", "rust_lexer_sha256"] {
            if let Some(sha_val) = pt.get(sha_key)
                && !sha_val.is_null()
            {
                let s = sha_val
                    .as_str()
                    .ok_or_else(|| format!("{label}: history[{idx}].{sha_key} must be string"))?;
                if !is_hex64(s) {
                    return Err(format!(
                        "{label}: history[{idx}].{sha_key} invalid 64-hex `{s}`"
                    ));
                }
            }
        }
    }

    Ok(doc)
}

#[cfg(test)]
mod tests {
    use super::{parse_args, validate_data_dir, validate_host_json};
    use crate::repo_root;
    use std::fs;

    #[test]
    fn existing_dashboard_data_validates_cleanly() {
        let root = repo_root().expect("repo root");
        let data_dir = root.join("wiki/benchmarks/data");
        let count = validate_data_dir(&data_dir).expect("existing dashboard JSONs must validate");
        assert!(count >= 1, "expected at least one host data JSON");
    }

    #[test]
    fn validator_rejects_corrupt_and_invalid_host_json() {
        let tmp =
            std::env::temp_dir().join(format!("omega-bench-validate-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();

        let bad_passed = tmp.join("bad_passed.json");
        fs::write(
            &bad_passed,
            r#"{
              "target": "linux_x86_64",
              "machine_id": "test",
              "revision": "abcdef12345",
              "date": "2026-12-08",
              "profiles": [{
                "id": "omega-in-rust",
                "compile": { "passed": 5, "total": 3, "workloads": [] }
              }],
              "history": []
            }"#,
        )
        .unwrap();
        let err = validate_host_json(&bad_passed).unwrap_err();
        assert!(err.contains("compile.passed (5) > total (3)"), "{err}");

        let bad_sha = tmp.join("bad_sha.json");
        fs::write(
            &bad_sha,
            r#"{
              "target": "linux_x86_64",
              "machine_id": "test",
              "revision": "abcdef12345",
              "date": "2026-12-08",
              "omega_sha256": "not-a-sha",
              "profiles": [{ "id": "omega-in-rust" }],
              "history": []
            }"#,
        )
        .unwrap();
        let err = validate_host_json(&bad_sha).unwrap_err();
        assert!(err.contains("64 hex chars"), "{err}");

        let upgraded = tmp.join("upgraded.json");
        fs::write(
            &upgraded,
            r#"{
              "target": "linux_x86_64",
              "machine_id": "test",
              "revision": "abcdef12345",
              "date": "2026-12-08",
              "omega_sha256": "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
              "rust_lexer_sha256": "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210",
              "profiles": [{
                "id": "omega-in-rust",
                "build_wall_s": 120.0,
                "compile": {
                  "passed": 1,
                  "total": 1,
                  "workloads": [{
                    "name": "proof_heavy",
                    "status": "PASS",
                    "wall_ms": 3792.5,
                    "wall_min_ms": 3750.0,
                    "wall_max_ms": 3840.0,
                    "wall_spread_pct": 2.4,
                    "overhead_stages": {
                      "open_execute_build": 210.0,
                      "open_resolve_sources": 1350.0,
                      "open_dep_handoff": 620.0,
                      "product_advisories": 45.0,
                      "product_overhead": 20.0
                    },
                    "unaccounted_ms": 35.0
                  }]
                }
              }],
              "history": [{
                "date": "2026-12-08",
                "revision": "abcdef12345",
                "profile": "omega-in-rust",
                "omega_sha256": "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
                "rust_lexer_sha256": "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210"
              }]
            }"#,
        )
        .unwrap();
        validate_host_json(&upgraded).expect("upgraded host JSON must validate");

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn cli_parser_checks_bounds_and_modes() {
        let ok = parse_args(&[
            "--mode".into(),
            "build".into(),
            "--runs".into(),
            "5".into(),
            "--warmup".into(),
            "1".into(),
            "--stage-runs".into(),
            "3".into(),
        ])
        .unwrap();
        assert_eq!(ok.mode.as_deref(), Some("build"));
        assert_eq!(ok.runs, Some(5));
        assert_eq!(ok.warmup, Some(1));
        assert_eq!(ok.stage_runs, Some(3));

        assert!(parse_args(&["--warmup".into(), "9".into()]).is_err());
        assert!(parse_args(&["--mode".into(), "invalid".into()]).is_err());
        assert!(parse_args(&["--runs".into(), "0".into()]).is_err());
    }
}
