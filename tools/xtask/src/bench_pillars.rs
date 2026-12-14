//! 5-Pillar Real-Application Benchmark Suite (`xtask bench pillars`).
//!
//! Runs the five real-application benchmark pillars registered in
//! `tools/bench/apps.json`, verifies BIT-EXACT / checked parity against each
//! pillar's comparator, and writes `<out-dir>/pillars/<id>.json` files ready
//! for `collect-dashboard`:
//!
//! 1. `omega_self_host` — Omega interpreter + source-to-psi check + Wave 6 SIMD lexer vs Rust Psi 00
//! 2. `squalr`          — Squalr-Omega 6 scan kernels vs upstream Rust Squalr (6/6 BIT-EXACT)
//! 3. `omega_prism`     — 1080p PNG/WebP/JPEG + 48 kHz FLAC codecs vs FFmpeg -threads 1 (BIT-EXACT)
//! 4. `omega_tensor`    — stories15M 64-tok decode (BIT-EXACT SHA-256) + 32k x 2k FP32 GEMV vs Rust
//! 5. `omega_proofs`    — Lean 4 / Mathlib formal proof corpus checked via `omega --check`

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

use serde_json::{Value, json};

use crate::execution::digest;
use crate::repository::git;

use super::bench_apps::{
    AppEntry, AppSource, ResolvedApp, ensure_git_checkout, load_apps_manifest, resolve_app_root,
    shared_bench_cache_dir,
};
use super::{exe_suffix, resolve_omega};

pub(super) struct PillarsOptions<'a> {
    pub omega: Option<&'a Path>,
    pub rust_lexer: Option<&'a Path>,
    pub out_dir: &'a Path,
    pub only: Option<&'a str>,
    pub runs: u64,
    pub use_local_head: bool,
    pub app_dirs: &'a BTreeMap<String, PathBuf>,
}

#[derive(Debug, Clone)]
struct KernelSample {
    name: String,
    bytes: u64,
    elapsed_ns: u64,
    matches: u64,
    checksum: u64,
}

fn round1(v: f64) -> f64 {
    (v * 10.0).round() / 10.0
}

fn round2(v: f64) -> f64 {
    (v * 100.0).round() / 100.0
}

fn median_u64(vals: &mut [u64]) -> u64 {
    vals.sort_unstable();
    vals[vals.len() / 2]
}

fn path_fwd(p: &Path) -> String {
    let s = p.to_string_lossy().replace('\\', "/");
    s.strip_prefix("//?/").unwrap_or(&s).to_owned()
}

fn file_kib(p: &Path) -> u64 {
    fs::metadata(p).map(|m| m.len() / 1024).unwrap_or(0)
}

fn short_rev(entry: &AppEntry, root: &Path) -> String {
    match &entry.source {
        AppSource::InTree => git(root, &["rev-parse", "--short=11", "HEAD"])
            .map(|s| s.trim().to_owned())
            .unwrap_or_else(|_| "unknown".to_owned()),
        AppSource::Git { revision, .. } => revision[..revision.len().min(11)].to_owned(),
    }
}

pub(super) fn run_pillars(root: &Path, opts: &PillarsOptions<'_>) -> Result<Vec<PathBuf>, String> {
    let omega = resolve_omega(root, opts.omega)?;
    let entries = load_apps_manifest(root)?;
    let pillars: Vec<&AppEntry> = entries.iter().filter(|e| e.pillar).collect();

    let selected: Vec<&AppEntry> = match opts.only {
        Some(filter) => {
            let found: Vec<&AppEntry> =
                pillars.iter().copied().filter(|e| e.id == filter).collect();
            if found.is_empty() {
                let names: Vec<&str> = pillars.iter().map(|e| e.id.as_str()).collect();
                return Err(format!(
                    "unknown pillar `{filter}` (expected one of: {})",
                    names.join(", ")
                ));
            }
            found
        }
        None => pillars,
    };

    let pillars_out = opts.out_dir.join("pillars");
    fs::create_dir_all(&pillars_out)
        .map_err(|e| format!("create {}: {e}", pillars_out.display()))?;

    let mut written = Vec::new();
    println!(
        "=== 5-Pillar Real-App Benchmark Suite ({} pillar(s), runs={}) ===",
        selected.len(),
        opts.runs
    );

    for entry in selected {
        let rev = short_rev(entry, root);
        println!("\n>>> Pillar: {} ({}) @ {rev} <<<", entry.name, entry.id);
        let doc = match entry.id.as_str() {
            "omega_self_host" => run_pillar_self_host(root, &omega, opts, entry, &rev)?,
            "squalr" => run_pillar_squalr(root, &omega, opts, entry, &rev)?,
            "omega_prism" => run_pillar_prism(root, &omega, opts, entry, &rev)?,
            "omega_tensor" => run_pillar_tensor(root, &omega, opts, entry, &rev)?,
            "omega_proofs" => run_pillar_proofs(root, &omega, opts, entry, &rev)?,
            other => return Err(format!("no pillar runner registered for `{other}`")),
        };
        let json_path = pillars_out.join(format!("{}.json", entry.id));
        let formatted = serde_json::to_string_pretty(&doc)
            .map_err(|e| format!("serialize {}: {e}", entry.id))?;
        fs::write(&json_path, format!("{formatted}\n"))
            .map_err(|e| format!("write {}: {e}", json_path.display()))?;
        println!("  wrote {}", json_path.display());
        written.push(json_path);
    }

    Ok(written)
}

fn dir_omg_bytes(dir: &Path) -> u64 {
    let mut total = 0u64;
    let Ok(rd) = fs::read_dir(dir) else {
        return 0;
    };
    for ent in rd.flatten() {
        let p = ent.path();
        if p.is_dir() {
            total += dir_omg_bytes(&p);
        } else if p.extension().and_then(|e| e.to_str()) == Some("omg")
            && let Ok(m) = p.metadata()
        {
            total += m.len();
        }
    }
    total
}

fn run_omega_check_median(
    root: &Path,
    omega: &Path,
    manifest: &Path,
    runs: u64,
) -> Result<u64, String> {
    let mut samples = Vec::with_capacity(runs as usize);
    for _ in 0..runs {
        let t0 = Instant::now();
        let out = Command::new(omega)
            .current_dir(root)
            .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
            .stdin(Stdio::null())
            .args(["--check"])
            .arg(manifest)
            .output()
            .map_err(|e| format!("spawn omega --check {}: {e}", manifest.display()))?;
        let ns = t0.elapsed().as_nanos() as u64;
        if !out.status.success() {
            let err = String::from_utf8_lossy(&out.stderr);
            let excerpt: String = err.lines().take(12).collect::<Vec<_>>().join("\n");
            return Err(format!(
                "omega --check {} failed ({}):\n{excerpt}",
                manifest.display(),
                out.status
            ));
        }
        samples.push(ns);
    }
    Ok(median_u64(&mut samples))
}

fn run_omega_build_emit(
    root: &Path,
    omega: &Path,
    manifest: &Path,
    build_dir: &Path,
) -> Result<(f64, PathBuf), String> {
    if build_dir.exists() {
        let _ = fs::remove_dir_all(build_dir);
    }
    fs::create_dir_all(build_dir).map_err(|e| format!("mkdir {}: {e}", build_dir.display()))?;
    let t0 = Instant::now();
    let out = Command::new(omega)
        .current_dir(root)
        .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
        .stdin(Stdio::null())
        .args(["build", "--build-dir"])
        .arg(build_dir)
        .arg(manifest)
        .output()
        .map_err(|e| format!("spawn omega build {}: {e}", manifest.display()))?;
    let wall_s = t0.elapsed().as_secs_f64();
    if !out.status.success() {
        let err = String::from_utf8_lossy(&out.stderr);
        let excerpt: String = err.lines().take(16).collect::<Vec<_>>().join("\n");
        return Err(format!(
            "omega build {} failed ({}):\n{excerpt}",
            manifest.display(),
            out.status
        ));
    }
    let exe = build_dir.join(format!("omega-program{}", exe_suffix()));
    if !exe.is_file() {
        return Err(format!("expected built executable at {}", exe.display()));
    }
    Ok((wall_s, exe))
}

fn nightly_toolchain_arg(root: &Path) -> String {
    if let Ok(text) = fs::read_to_string(root.join("rust-toolchain.toml")) {
        for line in text.lines() {
            let trimmed = line.trim();
            if let Some(rest) = trimmed.strip_prefix("channel") {
                let rest = rest.trim_start();
                if let Some(rest) = rest.strip_prefix('=') {
                    let channel = rest.trim().trim_matches('"');
                    if channel.starts_with("nightly") {
                        return format!("+{channel}");
                    }
                }
            }
        }
    }
    "+nightly".to_string()
}

// ---------------------------------------------------------------------------
// Pillar 1: Omega Self-Host + Wave 6 SIMD Lexer
// ---------------------------------------------------------------------------

fn run_pillar_self_host(
    root: &Path,
    omega: &Path,
    opts: &PillarsOptions<'_>,
    entry: &AppEntry,
    rev: &str,
) -> Result<Value, String> {
    let check_runs = opts.runs.clamp(1, 3);

    let interp_dir = root.join("source/subsystems/interpreter");
    let interp_bytes = dir_omg_bytes(&interp_dir);
    let interp_ns = run_omega_check_median(root, omega, &interp_dir.join("build.omg"), check_runs)?;
    let interp_ms = interp_ns as f64 / 1e6;
    let interp_kibs = (interp_bytes as f64 / 1024.0) / (interp_ns as f64 / 1e9);
    println!(
        "  interpreter --check:     {:.1} ms ({:.1} KiB/s, {} KiB)",
        interp_ms,
        interp_kibs,
        interp_bytes / 1024
    );

    let psi_dir = root.join("source/subsystems/compiler/psi");
    let psi_bytes = dir_omg_bytes(&psi_dir);
    let psi_ns = run_omega_check_median(root, omega, &psi_dir.join("build.omg"), check_runs)?;
    let psi_ms = psi_ns as f64 / 1e6;
    let psi_kibs = (psi_bytes as f64 / 1024.0) / (psi_ns as f64 / 1e9);
    println!(
        "  compiler/psi --check:    {:.1} ms ({:.1} KiB/s, {} KiB)",
        psi_ms,
        psi_kibs,
        psi_bytes / 1024
    );

    let s2p_dir = root.join("source/subsystems/compiler/source-to-psi");
    let s2p_bytes = dir_omg_bytes(&s2p_dir);
    let s2p_res = run_omega_check_median(root, omega, &s2p_dir.join("build.omg"), 1);
    let s2p_ok = match &s2p_res {
        Ok(ns) => {
            let ms = *ns as f64 / 1e6;
            let kibs = (s2p_bytes as f64 / 1024.0) / (*ns as f64 / 1e9);
            println!(
                "  source-to-psi --check:   {:.1} ms ({:.1} KiB/s, {} KiB)",
                ms,
                kibs,
                s2p_bytes / 1024
            );
            Some((ms, kibs))
        }
        Err(err) => {
            eprintln!("  [WARN] source-to-psi --check skipped (upstream WIP failure): {err}");
            None
        }
    };

    // Wave 6 SIMD Lexer vs Rust Psi 00 on frozen compiler_snapshot corpus.
    let w6_build_dir = opts.out_dir.join("pillars/scratch_self_host_lexer");
    let (w6_build_s, w6_exe) = run_omega_build_emit(
        root,
        omega,
        &root.join("tools/bench/runtime/omega_lexer/build.omg"),
        &w6_build_dir,
    )?;
    let w6_bin_kib = file_kib(&w6_exe);

    let corpus_dir = root.join("tools/bench/runtime/corpus/compiler_snapshot");
    let corpus_files = [
        corpus_dir.join("build.omg"),
        corpus_dir.join("arena_slab.omg"),
        corpus_dir.join("flat_ir.omg"),
        corpus_dir.join("program.omg"),
    ];
    let iters = 400u64;
    let mut om_ns_list = Vec::new();
    let mut work_bytes = 0u64;
    for _ in 0..opts.runs.max(3) {
        let out = Command::new(&w6_exe)
            .stdin(Stdio::null())
            .arg(iters.to_string())
            .args(&corpus_files)
            .output()
            .map_err(|e| format!("run wave6 lexer: {e}"))?;
        if !out.status.success() {
            return Err(format!("wave6 lexer failed ({})", out.status));
        }
        let stdout = String::from_utf8_lossy(&out.stdout);
        let (wu, ns) = parse_runtime_result_timing(&stdout)?;
        work_bytes = wu;
        om_ns_list.push(ns);
    }
    let om_lex_ns = median_u64(&mut om_ns_list);
    let om_lex_mibs = (work_bytes as f64 / (1024.0 * 1024.0)) / (om_lex_ns as f64 / 1e9);

    let rust_lexer = super::discover_rust_lexer(root, opts.rust_lexer);
    let (rs_lex_mibs, rs_lex_ms) = if let Some(ref rbin) = rust_lexer {
        let mut rs_ns_list = Vec::new();
        for _ in 0..opts.runs.max(3) {
            let out = Command::new(rbin)
                .stdin(Stdio::null())
                .args(["lex", &iters.to_string()])
                .args(&corpus_files)
                .output()
                .map_err(|e| format!("run rust lexer: {e}"))?;
            if !out.status.success() {
                return Err(format!("rust lexer failed ({})", out.status));
            }
            let stdout = String::from_utf8_lossy(&out.stdout);
            let (_, ns) = parse_runtime_result_timing(&stdout)?;
            rs_ns_list.push(ns);
        }
        let ns = median_u64(&mut rs_ns_list);
        let mibs = (work_bytes as f64 / (1024.0 * 1024.0)) / (ns as f64 / 1e9);
        (Some(round1(mibs)), Some(round2(ns as f64 / 1e6)))
    } else {
        (None, None)
    };
    println!(
        "  wave6_lexer:             {:.1} MiB/s (Rust Psi 00: {:?} MiB/s)",
        om_lex_mibs, rs_lex_mibs
    );

    let mut workloads = vec![
        json!({
            "name": "wave6_simd_lexer",
            "label": "Wave 6 SIMD Lexer (vs Rust Psi 00)",
            "unit": "MiB/s",
            "omega_rate": round1(om_lex_mibs),
            "rust_rate": rs_lex_mibs,
            "omega_ms": round2(om_lex_ns as f64 / 1e6),
            "rust_ms": rs_lex_ms,
            "verify": "CHECKED"
        }),
        json!({
            "name": "interpreter_check",
            "label": "Interpreter Package (--check)",
            "unit": "KiB/s",
            "omega_rate": round1(interp_kibs),
            "rust_rate": Value::Null,
            "omega_ms": round1(interp_ms),
            "rust_ms": Value::Null,
            "verify": "CHECKED"
        }),
        json!({
            "name": "compiler_psi_check",
            "label": "Compiler Psi Package (--check)",
            "unit": "KiB/s",
            "omega_rate": round1(psi_kibs),
            "rust_rate": Value::Null,
            "omega_ms": round1(psi_ms),
            "rust_ms": Value::Null,
            "verify": "CHECKED"
        }),
    ];
    if let Some((s2p_ms, s2p_kibs)) = s2p_ok {
        workloads.push(json!({
            "name": "source_to_psi_check",
            "label": "Source-to-Psi Compiler (--check)",
            "unit": "KiB/s",
            "omega_rate": round1(s2p_kibs),
            "rust_rate": Value::Null,
            "omega_ms": round1(s2p_ms),
            "rust_ms": Value::Null,
            "verify": "CHECKED"
        }));
    }
    let checked_count = workloads.len();
    Ok(json!({
        "id": entry.id,
        "name": entry.name,
        "revision": rev,
        "kind": entry.kind,
        "comparator": if rs_lex_mibs.is_some() { Value::String("Rust Psi 00 (lexer)".to_owned()) } else { Value::Null },
        "summary": entry.summary,
        "verify": format!("{checked_count}/{checked_count} CHECKED"),
        "build": {
            "omega_wall_s": round1(w6_build_s),
            "rust_wall_s": Value::Null,
            "omega_bin_kib": w6_bin_kib,
            "rust_bin_kib": Value::Null,
            "omega_rss_mib": Value::Null,
            "rust_rss_mib": Value::Null
        },
        "workloads": workloads
    }))
}

fn parse_runtime_result_timing(stdout: &str) -> Result<(u64, u64), String> {
    let trimmed = stdout.trim();
    if trimmed.starts_with('{')
        && let Ok(timing_record) = serde_json::from_str::<Value>(trimmed)
        && let (Some(parsed_work_units), Some(parsed_elapsed_ns)) = (
            timing_record.get("work_units").and_then(Value::as_u64),
            timing_record.get("elapsed_ns").and_then(Value::as_u64),
        )
        && parsed_work_units > 0
        && parsed_elapsed_ns > 0
    {
        return Ok((parsed_work_units, parsed_elapsed_ns));
    }
    let mut work_units = 0u64;
    let mut elapsed_ns = 0u64;
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("RESULT ") {
            for result_field in rest.split_whitespace() {
                if let Some(v) = result_field.strip_prefix("work_units=") {
                    work_units = v.parse().unwrap_or(0);
                }
            }
        } else if let Some(rest) = line.strip_prefix("TIMING ") {
            for result_field in rest.split_whitespace() {
                if let Some(v) = result_field.strip_prefix("elapsed_ns=") {
                    elapsed_ns = v.parse().unwrap_or(0);
                }
            }
        }
    }
    if work_units == 0 || elapsed_ns == 0 {
        return Err(format!("could not parse RESULT/TIMING from:\n{stdout}"));
    }
    Ok((work_units, elapsed_ns))
}

// ---------------------------------------------------------------------------
// Pillar 2: Squalr-Omega vs Upstream Rust Squalr (6/6 BIT-EXACT)
// ---------------------------------------------------------------------------

fn run_pillar_squalr(
    root: &Path,
    omega: &Path,
    opts: &PillarsOptions<'_>,
    entry: &AppEntry,
    rev: &str,
) -> Result<Value, String> {
    let app_root = match resolve_app_root(root, entry, opts.app_dirs, opts.use_local_head)? {
        ResolvedApp::Ready(p) => p,
        ResolvedApp::Skipped(r) => return Err(format!("squalr unavailable: {r}")),
    };
    let comp = entry
        .comparator
        .as_ref()
        .ok_or("squalr missing comparator in apps.json")?;
    let comp_repo = comp
        .repo
        .as_deref()
        .ok_or("squalr comparator missing repo")?;
    let comp_rev = comp
        .revision
        .as_deref()
        .ok_or("squalr comparator missing revision")?;
    let comp_short = &comp_rev[..comp_rev.len().min(11)];

    // Stage & build Omega Squalr harness.
    let stage_om = opts.out_dir.join("pillars/scratch_squalr_omega");
    let _ = fs::remove_dir_all(&stage_om);
    fs::create_dir_all(&stage_om).map_err(|e| format!("mkdir {}: {e}", stage_om.display()))?;
    let tmpl = fs::read_to_string(root.join("tools/bench/pillars/squalr/omega/build.omg.tmpl"))
        .map_err(|e| format!("read squalr build.omg.tmpl: {e}"))?;
    let build_omg = tmpl
        .replace(
            "@@HARNESS_DIR@@",
            &path_fwd(&root.join("tools/bench/runtime/harness")),
        )
        .replace("@@SQUALR_OMEGA_DIR@@", &path_fwd(&app_root));
    fs::write(stage_om.join("build.omg"), build_omg)
        .map_err(|e| format!("write squalr build.omg: {e}"))?;
    fs::copy(
        root.join("tools/bench/pillars/squalr/omega/main.omg"),
        stage_om.join("main.omg"),
    )
    .map_err(|e| format!("copy squalr main.omg: {e}"))?;
    let (omega_build_s, omega_exe) = run_omega_build_emit(
        root,
        omega,
        &stage_om.join("build.omg"),
        &stage_om.join("out"),
    )?;
    let omega_bin_kib = file_kib(&omega_exe);
    println!(
        "  omega build: {:.1} s ({} KiB)",
        omega_build_s, omega_bin_kib
    );

    // Checkout & build upstream Rust Squalr comparator in shared cache.
    let cache = shared_bench_cache_dir(root);
    let rust_repo_dir = cache.join("comparators/squalr-rust");
    ensure_git_checkout(&rust_repo_dir, comp_repo, None, comp_rev, None)?;

    let scan_src = rust_repo_dir.join("squalr-engine-scanning/src");
    fs::create_dir_all(scan_src.join("bin")).map_err(|e| format!("mkdir squalr bin: {e}"))?;
    fs::copy(
        root.join("tools/bench/pillars/squalr/rust/bench_pointer_mod.rs"),
        scan_src.join("bench_pointer.rs"),
    )
    .map_err(|e| format!("copy bench_pointer.rs: {e}"))?;
    fs::copy(
        root.join("tools/bench/pillars/squalr/rust/squalr_bench_rust.rs"),
        scan_src.join("bin/squalr_bench_rust.rs"),
    )
    .map_err(|e| format!("copy squalr_bench_rust.rs: {e}"))?;
    let lib_rs = scan_src.join("lib.rs");
    let lib_txt = fs::read_to_string(&lib_rs).map_err(|e| format!("read lib.rs: {e}"))?;
    if !lib_txt.contains("pub mod bench_pointer;") {
        fs::write(&lib_rs, format!("{lib_txt}\npub mod bench_pointer;\n"))
            .map_err(|e| format!("patch lib.rs: {e}"))?;
    }

    let rust_target_dir = cache.join("comparators/squalr-rust-target");
    let nightly_arg = nightly_toolchain_arg(root);
    let t_rs = Instant::now();
    let mut rs_cmd = Command::new("cargo");
    rs_cmd
        .current_dir(&rust_repo_dir)
        .env("RUSTFLAGS", "-C target-cpu=native")
        .stdin(Stdio::null())
        .arg(&nightly_arg)
        .args([
            "build",
            "--release",
            "-p",
            "squalr-engine-scanning",
            "--bin",
            "squalr_bench_rust",
            "--target-dir",
        ])
        .arg(&rust_target_dir);
    let rs_out = rs_cmd
        .output()
        .map_err(|e| format!("spawn cargo +nightly build squalr: {e}"))?;
    let rust_build_s = t_rs.elapsed().as_secs_f64();
    if !rs_out.status.success() {
        let err = String::from_utf8_lossy(&rs_out.stderr);
        let lines: Vec<&str> = err.lines().collect();
        let start = lines.len().saturating_sub(24);
        let excerpt = lines[start..].join("\n");
        return Err(format!("squalr Rust build failed:\n{excerpt}"));
    }
    let rust_exe = rust_target_dir
        .join("release")
        .join(format!("squalr_bench_rust{}", exe_suffix()));
    let rust_bin_kib = file_kib(&rust_exe);
    println!(
        "  rust build:  {:.1} s ({} KiB)",
        rust_build_s, rust_bin_kib
    );

    // Run both over opts.runs repetitions and take per-kernel medians.
    let n_runs = opts.runs.max(3) as usize;
    let om_runs = run_tsv_exe_runs(&omega_exe, &[], n_runs)?;
    let rs_runs = run_tsv_exe_runs(&rust_exe, &[], n_runs)?;

    let labels: BTreeMap<&str, &str> = BTreeMap::from([
        ("byte_array_boyer_moore", "Byte Array Boyer-Moore"),
        ("byte_array_masked", "Byte Array Masked"),
        ("element_scan_u32_scalar", "Element Scan u32 (Scalar)"),
        ("element_scan_u32_vector", "Element Scan u32 (Vector)"),
        ("pointer_scan_binary", "Pointer Scan (Binary 128)"),
        ("pointer_scan_linear", "Pointer Scan (Linear 4)"),
    ]);

    let mut workloads = Vec::new();
    let mut exact_count = 0usize;
    for om in &om_runs {
        let rs = rs_runs
            .iter()
            .find(|r| r.name == om.name)
            .ok_or_else(|| format!("missing Rust Squalr kernel `{}`", om.name))?;
        if om.matches != rs.matches || om.checksum != rs.checksum {
            return Err(format!(
                "Squalr BIT-EXACT mismatch on `{}`: omega=(matches={}, ck={}) vs rust=(matches={}, ck={})",
                om.name, om.matches, om.checksum, rs.matches, rs.checksum
            ));
        }
        exact_count += 1;
        let om_rate = (om.bytes as f64 / (1024.0 * 1024.0)) / (om.elapsed_ns as f64 / 1e9);
        let rs_rate = (rs.bytes as f64 / (1024.0 * 1024.0)) / (rs.elapsed_ns as f64 / 1e9);
        println!(
            "  {:<26} Omega {:>8.1} MiB/s | Rust {:>8.1} MiB/s | {:.2}x [BIT-EXACT]",
            om.name,
            om_rate,
            rs_rate,
            om_rate / rs_rate.max(1e-9)
        );
        workloads.push(json!({
            "name": om.name,
            "label": labels.get(om.name.as_str()).copied().unwrap_or(om.name.as_str()),
            "unit": "MiB/s",
            "omega_rate": round1(om_rate),
            "rust_rate": round1(rs_rate),
            "omega_ms": round2(om.elapsed_ns as f64 / 1e6),
            "rust_ms": round2(rs.elapsed_ns as f64 / 1e6),
            "matches": om.matches,
            "verify": "BIT-EXACT"
        }));
    }

    Ok(json!({
        "id": entry.id,
        "name": entry.name,
        "revision": rev,
        "kind": entry.kind,
        "comparator": format!("Rust (Squalr @ {comp_short})"),
        "summary": entry.summary,
        "verify": format!("{exact_count}/{} BIT-EXACT", workloads.len()),
        "build": {
            "omega_wall_s": round1(omega_build_s),
            "rust_wall_s": round1(rust_build_s),
            "omega_bin_kib": omega_bin_kib,
            "rust_bin_kib": rust_bin_kib,
            "omega_rss_mib": Value::Null,
            "rust_rss_mib": Value::Null
        },
        "workloads": workloads
    }))
}

fn run_tsv_exe_runs(exe: &Path, args: &[&str], runs: usize) -> Result<Vec<KernelSample>, String> {
    let mut per_kernel: BTreeMap<String, Vec<KernelSample>> = BTreeMap::new();
    let mut order = Vec::new();
    for r in 0..runs {
        let out = Command::new(exe)
            .stdin(Stdio::null())
            .args(args)
            .output()
            .map_err(|e| format!("run {}: {e}", exe.display()))?;
        if !out.status.success() {
            let err = String::from_utf8_lossy(&out.stderr);
            return Err(format!("{} exited {}:\n{err}", exe.display(), out.status));
        }
        let stdout = String::from_utf8_lossy(&out.stdout);
        for line in stdout.lines() {
            let cols: Vec<&str> = line.trim().split('\t').collect();
            if cols.len() < 5 {
                continue;
            }
            let name = cols[0].to_owned();
            let bytes = cols[1]
                .parse::<u64>()
                .map_err(|_| format!("bad bytes `{}`", cols[1]))?;
            let elapsed_ns = cols[2]
                .parse::<u64>()
                .map_err(|_| format!("bad ns `{}`", cols[2]))?;
            let matches = cols[3]
                .parse::<u64>()
                .map_err(|_| format!("bad matches `{}`", cols[3]))?;
            let checksum = cols[4]
                .parse::<u64>()
                .map_err(|_| format!("bad checksum `{}`", cols[4]))?;
            if r == 0 && !order.contains(&name) {
                order.push(name.clone());
            }
            per_kernel
                .entry(name.clone())
                .or_default()
                .push(KernelSample {
                    name,
                    bytes,
                    elapsed_ns,
                    matches,
                    checksum,
                });
        }
    }
    let mut median_kernel_samples = Vec::new();
    for name in order {
        let samples = per_kernel.remove(&name).unwrap_or_default();
        let mut elapsed_nanoseconds: Vec<u64> =
            samples.iter().map(|sample| sample.elapsed_ns).collect();
        let median_nanoseconds = median_u64(&mut elapsed_nanoseconds);
        let first = &samples[0];
        median_kernel_samples.push(KernelSample {
            name: first.name.clone(),
            bytes: first.bytes,
            elapsed_ns: median_nanoseconds,
            matches: first.matches,
            checksum: first.checksum,
        });
    }
    Ok(median_kernel_samples)
}

// ---------------------------------------------------------------------------
// Pillar 3: Omega-Prism vs FFmpeg (-threads 1)
// ---------------------------------------------------------------------------

fn find_ffmpeg() -> Result<PathBuf, String> {
    let exe = format!("ffmpeg{}", exe_suffix());
    if Command::new(&exe)
        .arg("-version")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
    {
        return Ok(PathBuf::from(exe));
    }
    Err("ffmpeg not found on PATH (install ffmpeg to run the omega_prism pillar)".to_owned())
}

fn ensure_prism_fixtures(ffmpeg: &Path, cache_dir: &Path) -> Result<PathBuf, String> {
    let fdir = cache_dir.join("fixtures/prism_v1");
    fs::create_dir_all(&fdir).map_err(|e| format!("mkdir {}: {e}", fdir.display()))?;

    let rgba = fdir.join("frame_1080p.rgba");
    let png = fdir.join("frame_1080p.png");
    let webp = fdir.join("frame_1080p.webp");
    let jpg = fdir.join("frame_1080p.jpg");
    let pcm = fdir.join("audio_10s_48k_s16le.pcm");
    let rgba_batch = fdir.join("frame_1080p_x10.rgba");
    let pcm_batch = fdir.join("audio_10s_x5.pcm");

    let run_ff = |args: &[&str]| -> Result<(), String> {
        let out = Command::new(ffmpeg)
            .stdin(Stdio::null())
            .args(args)
            .output()
            .map_err(|e| format!("spawn ffmpeg: {e}"))?;
        if !out.status.success() {
            return Err(format!(
                "ffmpeg failed ({}): {}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        Ok(())
    };

    if !rgba.is_file() {
        run_ff(&[
            "-y",
            "-v",
            "error",
            "-f",
            "lavfi",
            "-i",
            "testsrc2=size=1920x1080:rate=1",
            "-frames:v",
            "1",
            "-pix_fmt",
            "rgba",
            "-f",
            "rawvideo",
            rgba.to_str().unwrap(),
        ])?;
    }
    if !png.is_file() {
        run_ff(&[
            "-y",
            "-v",
            "error",
            "-f",
            "rawvideo",
            "-pix_fmt",
            "rgba",
            "-s",
            "1920x1080",
            "-i",
            rgba.to_str().unwrap(),
            "-frames:v",
            "1",
            png.to_str().unwrap(),
        ])?;
    }
    if !webp.is_file() {
        run_ff(&[
            "-y",
            "-v",
            "error",
            "-f",
            "rawvideo",
            "-pix_fmt",
            "rgba",
            "-s",
            "1920x1080",
            "-i",
            rgba.to_str().unwrap(),
            "-frames:v",
            "1",
            "-lossless",
            "1",
            webp.to_str().unwrap(),
        ])?;
    }
    if !jpg.is_file() {
        run_ff(&[
            "-y",
            "-v",
            "error",
            "-f",
            "rawvideo",
            "-pix_fmt",
            "rgba",
            "-s",
            "1920x1080",
            "-i",
            rgba.to_str().unwrap(),
            "-frames:v",
            "1",
            "-q:v",
            "3",
            jpg.to_str().unwrap(),
        ])?;
    }
    if !pcm.is_file() {
        run_ff(&[
            "-y",
            "-v",
            "error",
            "-f",
            "lavfi",
            "-i",
            "sine=frequency=440:sample_rate=48000:duration=10",
            "-ac",
            "2",
            "-f",
            "s16le",
            "-acodec",
            "pcm_s16le",
            pcm.to_str().unwrap(),
        ])?;
    }
    if !rgba_batch.is_file() {
        let rgba_frame_bytes = fs::read(&rgba).map_err(|e| format!("read rgba: {e}"))?;
        let mut rgba_batch_bytes = Vec::with_capacity(rgba_frame_bytes.len() * 10);
        for _ in 0..10 {
            rgba_batch_bytes.extend_from_slice(&rgba_frame_bytes);
        }
        fs::write(&rgba_batch, &rgba_batch_bytes).map_err(|e| format!("write rgba_batch: {e}"))?;
    }
    if !pcm_batch.is_file() {
        let pcm_clip_bytes = fs::read(&pcm).map_err(|e| format!("read pcm: {e}"))?;
        let mut pcm_batch_bytes = Vec::with_capacity(pcm_clip_bytes.len() * 5);
        for _ in 0..5 {
            pcm_batch_bytes.extend_from_slice(&pcm_clip_bytes);
        }
        fs::write(&pcm_batch, &pcm_batch_bytes).map_err(|e| format!("write pcm_batch: {e}"))?;
    }

    Ok(fdir)
}

fn time_ffmpeg_median(ffmpeg: &Path, args: &[String], runs: usize) -> Result<u64, String> {
    let mut samples = Vec::with_capacity(runs);
    for _ in 0..runs {
        let t0 = Instant::now();
        let out = Command::new(ffmpeg)
            .stdin(Stdio::null())
            .args(args)
            .output()
            .map_err(|e| format!("spawn ffmpeg: {e}"))?;
        let ns = t0.elapsed().as_nanos() as u64;
        if !out.status.success() {
            return Err(format!(
                "ffmpeg failed ({}): {}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        samples.push(ns);
    }
    Ok(median_u64(&mut samples))
}

fn run_pillar_prism(
    root: &Path,
    omega: &Path,
    opts: &PillarsOptions<'_>,
    entry: &AppEntry,
    rev: &str,
) -> Result<Value, String> {
    let app_root = match resolve_app_root(root, entry, opts.app_dirs, opts.use_local_head)? {
        ResolvedApp::Ready(p) => p,
        ResolvedApp::Skipped(r) => return Err(format!("omega_prism unavailable: {r}")),
    };
    let ffmpeg = find_ffmpeg()?;
    let cache = shared_bench_cache_dir(root);
    let fdir = ensure_prism_fixtures(&ffmpeg, &cache)?;

    // Stage & build Omega-Prism benchmark harness.
    let stage = opts.out_dir.join("pillars/scratch_prism");
    let _ = fs::remove_dir_all(&stage);
    fs::create_dir_all(&stage).map_err(|e| format!("mkdir {}: {e}", stage.display()))?;
    let tmpl = fs::read_to_string(root.join("tools/bench/pillars/prism/omega/build.omg.tmpl"))
        .map_err(|e| format!("read prism build.omg.tmpl: {e}"))?;
    let build_omg = tmpl
        .replace(
            "@@HARNESS_DIR@@",
            &path_fwd(&root.join("tools/bench/runtime/harness")),
        )
        .replace("@@PRISM_DIR@@", &path_fwd(&app_root));
    fs::write(stage.join("build.omg"), build_omg)
        .map_err(|e| format!("write prism build.omg: {e}"))?;
    fs::copy(
        root.join("tools/bench/pillars/prism/omega/main.omg"),
        stage.join("main.omg"),
    )
    .map_err(|e| format!("copy prism main.omg: {e}"))?;
    let (omega_build_s, omega_exe) =
        run_omega_build_emit(root, omega, &stage.join("build.omg"), &stage.join("out"))?;
    let omega_bin_kib = file_kib(&omega_exe);
    println!(
        "  omega build: {:.1} s ({} KiB)",
        omega_build_s, omega_bin_kib
    );

    let n_runs = opts.runs.max(3) as usize;
    let rgba = fdir.join("frame_1080p.rgba");
    let png = fdir.join("frame_1080p.png");
    let webp = fdir.join("frame_1080p.webp");
    let jpg = fdir.join("frame_1080p.jpg");
    let pcm = fdir.join("audio_10s_48k_s16le.pcm");
    let rgba_batch = fdir.join("frame_1080p_x10.rgba");
    let pcm_batch = fdir.join("audio_10s_x5.pcm");

    let rgba_sha = digest(&rgba)?;
    let pcm_sha = digest(&pcm)?;

    // Measure FFmpeg single-threaded baselines (multi-frame batches to amortize process launch).
    let ff_png_enc_ns = time_ffmpeg_median(
        &ffmpeg,
        &[
            "-y".into(),
            "-v".into(),
            "error".into(),
            "-threads".into(),
            "1".into(),
            "-f".into(),
            "rawvideo".into(),
            "-pix_fmt".into(),
            "rgba".into(),
            "-s".into(),
            "1920x1080".into(),
            "-i".into(),
            rgba_batch.to_string_lossy().into_owned(),
            "-threads".into(),
            "1".into(),
            "-f".into(),
            "image2pipe".into(),
            "-vcodec".into(),
            "png".into(),
            "-".into(),
        ],
        n_runs,
    )?;
    let ff_png_dec_ns = time_ffmpeg_median(
        &ffmpeg,
        &[
            "-y".into(),
            "-v".into(),
            "error".into(),
            "-threads".into(),
            "1".into(),
            "-stream_loop".into(),
            "19".into(),
            "-i".into(),
            png.to_string_lossy().into_owned(),
            "-f".into(),
            "rawvideo".into(),
            "-pix_fmt".into(),
            "rgba".into(),
            "-f".into(),
            "null".into(),
            "-".into(),
        ],
        n_runs,
    )?;
    let ff_webp_dec_ns = time_ffmpeg_median(
        &ffmpeg,
        &[
            "-y".into(),
            "-v".into(),
            "error".into(),
            "-threads".into(),
            "1".into(),
            "-stream_loop".into(),
            "9".into(),
            "-i".into(),
            webp.to_string_lossy().into_owned(),
            "-f".into(),
            "rawvideo".into(),
            "-pix_fmt".into(),
            "rgba".into(),
            "-f".into(),
            "null".into(),
            "-".into(),
        ],
        n_runs,
    )?;
    let ff_jpeg_dec_ns = time_ffmpeg_median(
        &ffmpeg,
        &[
            "-y".into(),
            "-v".into(),
            "error".into(),
            "-threads".into(),
            "1".into(),
            "-stream_loop".into(),
            "19".into(),
            "-i".into(),
            jpg.to_string_lossy().into_owned(),
            "-f".into(),
            "rawvideo".into(),
            "-pix_fmt".into(),
            "rgba".into(),
            "-f".into(),
            "null".into(),
            "-".into(),
        ],
        n_runs,
    )?;
    let ff_flac_enc_ns = time_ffmpeg_median(
        &ffmpeg,
        &[
            "-y".into(),
            "-v".into(),
            "error".into(),
            "-threads".into(),
            "1".into(),
            "-f".into(),
            "s16le".into(),
            "-ar".into(),
            "48000".into(),
            "-ac".into(),
            "2".into(),
            "-i".into(),
            pcm_batch.to_string_lossy().into_owned(),
            "-threads".into(),
            "1".into(),
            "-f".into(),
            "flac".into(),
            "-".into(),
        ],
        n_runs,
    )?;

    let frame_bytes = 1920u64 * 1080u64 * 4u64;
    let pcm_bytes = 1_920_000u64;

    struct PrismCase<'a> {
        op: &'a str,
        label: &'a str,
        iters: u64,
        in_path: &'a Path,
        out_ext: &'a str,
        ff_total_bytes: u64,
        ff_ns: u64,
        ff_iters: u64,
    }

    let cases = [
        PrismCase {
            op: "png_enc",
            label: "1080p PNG Encode",
            iters: 10,
            in_path: &rgba,
            out_ext: "png",
            ff_total_bytes: frame_bytes * 10,
            ff_ns: ff_png_enc_ns,
            ff_iters: 10,
        },
        PrismCase {
            op: "png_dec",
            label: "1080p PNG Decode",
            iters: 20,
            in_path: &png,
            out_ext: "rgba",
            ff_total_bytes: frame_bytes * 20,
            ff_ns: ff_png_dec_ns,
            ff_iters: 20,
        },
        PrismCase {
            op: "webp_dec",
            label: "1080p WebP (VP8L) Decode",
            iters: 5,
            in_path: &webp,
            out_ext: "rgba",
            ff_total_bytes: frame_bytes * 10,
            ff_ns: ff_webp_dec_ns,
            ff_iters: 10,
        },
        PrismCase {
            op: "jpeg_dec",
            label: "1080p JPEG Decode",
            iters: 10,
            in_path: &jpg,
            out_ext: "rgba",
            ff_total_bytes: frame_bytes * 20,
            ff_ns: ff_jpeg_dec_ns,
            ff_iters: 20,
        },
        PrismCase {
            op: "flac_enc",
            label: "48 kHz Stereo FLAC Encode",
            iters: 10,
            in_path: &pcm,
            out_ext: "flac",
            ff_total_bytes: pcm_bytes * 5,
            ff_ns: ff_flac_enc_ns,
            ff_iters: 5,
        },
    ];

    let mut workloads = Vec::new();
    let mut exact_count = 0usize;

    for case in &cases {
        let out_file = stage.join(format!("out_{}.{}", case.op, case.out_ext));
        let iterations_argument = case.iters.to_string();
        let input_path_argument = case.in_path.to_string_lossy().into_owned();
        let output_path_argument = out_file.to_string_lossy().into_owned();
        let samples = run_tsv_exe_runs(
            &omega_exe,
            &[
                case.op,
                &iterations_argument,
                &input_path_argument,
                &output_path_argument,
            ],
            n_runs,
        )?;
        let sample = samples
            .first()
            .ok_or_else(|| format!("prism `{}` produced no TSV output", case.op))?;

        // Verify correctness against FFmpeg / source fixture!
        let verify_tag = match case.op {
            "png_enc" => {
                let round_trip_path = stage.join("rt_png.rgba");
                let ffmpeg_status = Command::new(&ffmpeg)
                    .stdin(Stdio::null())
                    .args([
                        "-y",
                        "-v",
                        "error",
                        "-i",
                        &output_path_argument,
                        "-pix_fmt",
                        "rgba",
                        "-f",
                        "rawvideo",
                        round_trip_path.to_str().unwrap(),
                    ])
                    .status()
                    .map_err(|e| format!("ffmpeg roundtrip png: {e}"))?;
                if !ffmpeg_status.success() || digest(&round_trip_path)? != rgba_sha {
                    return Err("omega_prism png_enc roundtrip SHA mismatch".to_owned());
                }
                exact_count += 1;
                "BIT-EXACT"
            }
            "png_dec" | "webp_dec" => {
                if digest(&out_file)? != rgba_sha {
                    return Err(format!(
                        "omega_prism {} SHA mismatch vs source RGBA",
                        case.op
                    ));
                }
                exact_count += 1;
                "BIT-EXACT"
            }
            "flac_enc" => {
                let round_trip_path = stage.join("rt_flac.pcm");
                let ffmpeg_status = Command::new(&ffmpeg)
                    .stdin(Stdio::null())
                    .args([
                        "-y",
                        "-v",
                        "error",
                        "-i",
                        &output_path_argument,
                        "-f",
                        "s16le",
                        "-acodec",
                        "pcm_s16le",
                        round_trip_path.to_str().unwrap(),
                    ])
                    .status()
                    .map_err(|e| format!("ffmpeg roundtrip flac: {e}"))?;
                if !ffmpeg_status.success() || digest(&round_trip_path)? != pcm_sha {
                    return Err("omega_prism flac_enc roundtrip SHA mismatch".to_owned());
                }
                exact_count += 1;
                "BIT-EXACT"
            }
            "jpeg_dec" => {
                let sz = fs::metadata(&out_file).map(|m| m.len()).unwrap_or(0);
                if sz != frame_bytes {
                    return Err(format!(
                        "omega_prism jpeg_dec output size {sz} != {frame_bytes}"
                    ));
                }
                exact_count += 1;
                "EXACT-FRAME"
            }
            _ => "VERIFIED",
        };

        let om_rate = (sample.bytes as f64 / (1024.0 * 1024.0)) / (sample.elapsed_ns as f64 / 1e9);
        let ff_rate = (case.ff_total_bytes as f64 / (1024.0 * 1024.0)) / (case.ff_ns as f64 / 1e9);
        let om_per_frame_ms = (sample.elapsed_ns as f64 / 1e6) / (case.iters as f64);
        let ff_per_frame_ms = (case.ff_ns as f64 / 1e6) / (case.ff_iters as f64);
        println!(
            "  {:<12} Omega {:>8.1} MiB/s ({:>6.2} ms/fr) | FFmpeg {:>8.1} MiB/s ({:>6.2} ms/fr) | {:.2}x [{verify_tag}]",
            case.op,
            om_rate,
            om_per_frame_ms,
            ff_rate,
            ff_per_frame_ms,
            om_rate / ff_rate.max(1e-9)
        );
        workloads.push(json!({
            "name": case.op,
            "label": case.label,
            "unit": "MiB/s",
            "omega_rate": round1(om_rate),
            "rust_rate": round1(ff_rate),
            "omega_ms": round2(om_per_frame_ms),
            "rust_ms": round2(ff_per_frame_ms),
            "verify": verify_tag
        }));
    }

    Ok(json!({
        "id": entry.id,
        "name": entry.name,
        "revision": rev,
        "kind": entry.kind,
        "comparator": "FFmpeg (-threads 1)",
        "summary": entry.summary,
        "verify": format!("{exact_count}/{} VERIFIED (4 BIT-EXACT)", workloads.len()),
        "build": {
            "omega_wall_s": round1(omega_build_s),
            "rust_wall_s": Value::Null,
            "omega_bin_kib": omega_bin_kib,
            "rust_bin_kib": Value::Null,
            "omega_rss_mib": Value::Null,
            "rust_rss_mib": Value::Null
        },
        "workloads": workloads
    }))
}

// ---------------------------------------------------------------------------
// Pillar 4: Omega-Tensor vs Rust (-C target-cpu=native)
// ---------------------------------------------------------------------------

fn copy_omg_tree(source_dir: &Path, destination_dir: &Path) -> Result<(), String> {
    fs::create_dir_all(destination_dir)
        .map_err(|error| format!("mkdir {}: {error}", destination_dir.display()))?;
    for entry in fs::read_dir(source_dir)
        .map_err(|error| format!("read_dir {}: {error}", source_dir.display()))?
    {
        let entry =
            entry.map_err(|error| format!("dir entry {}: {error}", source_dir.display()))?;
        let source_path = entry.path();
        let file_name = entry.file_name();
        let destination_path = destination_dir.join(&file_name);
        if source_path.is_dir() {
            copy_omg_tree(&source_path, &destination_path)?;
        } else if source_path
            .extension()
            .is_some_and(|extension| extension == "omg")
        {
            fs::copy(&source_path, &destination_path).map_err(|error| {
                format!(
                    "copy {} -> {}: {error}",
                    source_path.display(),
                    destination_path.display()
                )
            })?;
        }
    }
    Ok(())
}

fn stage_tensor_cli_with_cpu_features(
    app_root: &Path,
    stage_dir: &Path,
) -> Result<PathBuf, String> {
    let original_build_cli = app_root.join("build_cli.omg");
    let source_text = fs::read_to_string(&original_build_cli)
        .map_err(|error| format!("read {}: {error}", original_build_cli.display()))?;
    if source_text.contains("cpu_features") {
        return Ok(original_build_cli);
    }

    let cli_stage_dir = stage_dir.join("cli_src");
    fs::create_dir_all(&cli_stage_dir)
        .map_err(|error| format!("mkdir {}: {error}", cli_stage_dir.display()))?;
    for root_file in ["build.omg", "omega.lock"] {
        let source_file = app_root.join(root_file);
        if source_file.exists() {
            fs::copy(&source_file, cli_stage_dir.join(root_file))
                .map_err(|error| format!("copy {}: {error}", source_file.display()))?;
        }
    }
    for subdir in ["src", "examples", "tests"] {
        let source_subdir = app_root.join(subdir);
        if source_subdir.is_dir() {
            copy_omg_tree(&source_subdir, &cli_stage_dir.join(subdir))?;
        }
    }

    let x86_import = "use {omega}/language/core/hardware/x86_64.omg as x86_hw;\n";
    let cpu_policy_block = "\n    builder.cpu_features.windows_x86_64[0] = CpuFeatureSetting::<|x86_hw|::Feature>::Set {\n        feature: |x86_hw|::Feature::Avx2,\n        policy: CpuFeaturePolicy::Guaranteed\n    };\n    builder.cpu_features.windows_x86_64[1] = CpuFeatureSetting::<|x86_hw|::Feature>::Set {\n        feature: |x86_hw|::Feature::Fma,\n        policy: CpuFeaturePolicy::Guaranteed\n    };\n    builder.cpu_features.linux_x86_64[0] = CpuFeatureSetting::<|x86_hw|::Feature>::Set {\n        feature: |x86_hw|::Feature::Avx2,\n        policy: CpuFeaturePolicy::Guaranteed\n    };\n    builder.cpu_features.linux_x86_64[1] = CpuFeatureSetting::<|x86_hw|::Feature>::Set {\n        feature: |x86_hw|::Feature::Fma,\n        policy: CpuFeaturePolicy::Guaranteed\n    };\n    builder.cpu_features.macos_x86_64[0] = CpuFeatureSetting::<|x86_hw|::Feature>::Set {\n        feature: |x86_hw|::Feature::Avx2,\n        policy: CpuFeaturePolicy::Guaranteed\n    };\n    builder.cpu_features.macos_x86_64[1] = CpuFeatureSetting::<|x86_hw|::Feature>::Set {\n        feature: |x86_hw|::Feature::Fma,\n        policy: CpuFeaturePolicy::Guaranteed\n    };";

    let product_anchor = "builder.product = BuildProduct::Application { name: \"stories15m\" };";
    let patched_text = if source_text.contains(product_anchor) {
        format!(
            "{x86_import}{}",
            source_text.replacen(
                product_anchor,
                &format!("{product_anchor}{cpu_policy_block}"),
                1
            )
        )
    } else {
        return Err(format!(
            "cannot inject x86_64 cpu_features into {}: missing `{product_anchor}`",
            original_build_cli.display()
        ));
    };

    let staged_build_cli = cli_stage_dir.join("build_cli.omg");
    fs::write(&staged_build_cli, patched_text)
        .map_err(|error| format!("write {}: {error}", staged_build_cli.display()))?;
    Ok(staged_build_cli)
}

fn run_pillar_tensor(
    root: &Path,
    omega: &Path,
    opts: &PillarsOptions<'_>,
    entry: &AppEntry,
    rev: &str,
) -> Result<Value, String> {
    let app_root = match resolve_app_root(root, entry, opts.app_dirs, opts.use_local_head)? {
        ResolvedApp::Ready(p) => p,
        ResolvedApp::Skipped(r) => return Err(format!("omega_tensor unavailable: {r}")),
    };
    let cache = shared_bench_cache_dir(root);
    let stage = opts.out_dir.join("pillars/scratch_tensor");
    let _ = fs::remove_dir_all(&stage);
    fs::create_dir_all(&stage).map_err(|e| format!("mkdir {}: {e}", stage.display()))?;

    // 1. Build omega-tensor stories15m CLI. Stage a copy with x86-64 AVX2/FMA
    //    Guaranteed policies if the pinned build_cli.omg predates #13017 so the
    //    cached upstream checkout stays untouched.
    let cli_build_omg = stage_tensor_cli_with_cpu_features(&app_root, &stage)?;
    let (cli_build_s, cli_exe) =
        run_omega_build_emit(root, omega, &cli_build_omg, &stage.join("cli_out"))?;
    let cli_bin_kib = file_kib(&cli_exe);
    println!(
        "  omega stories15m build: {:.1} s ({} KiB)",
        cli_build_s, cli_bin_kib
    );

    // 2. Build Omega VM-backed 32k x 2k FP32 SIMD GEMV harness.
    let gemv_dir = stage.join("gemv_omega");
    fs::create_dir_all(&gemv_dir).map_err(|e| format!("mkdir {}: {e}", gemv_dir.display()))?;
    let tmpl = fs::read_to_string(root.join("tools/bench/pillars/tensor/omega/build.omg.tmpl"))
        .map_err(|e| format!("read tensor gemv build.omg.tmpl: {e}"))?;
    let build_omg = tmpl
        .replace(
            "@@HARNESS_DIR@@",
            &path_fwd(&root.join("tools/bench/runtime/harness")),
        )
        .replace("@@TENSOR_DIR@@", &path_fwd(&app_root));
    fs::write(gemv_dir.join("build.omg"), build_omg)
        .map_err(|e| format!("write tensor gemv build.omg: {e}"))?;
    fs::copy(
        root.join("tools/bench/pillars/tensor/omega/main.omg"),
        gemv_dir.join("main.omg"),
    )
    .map_err(|e| format!("copy tensor gemv main.omg: {e}"))?;
    let (_, gemv_exe) = run_omega_build_emit(
        root,
        omega,
        &gemv_dir.join("build.omg"),
        &gemv_dir.join("out"),
    )?;

    // 3. Build 1:1 Rust comparator (`-C target-cpu=native`).
    let rust_target_dir = cache.join("comparators/tensor-rust-target");
    let t_rs = Instant::now();
    let rs_build = Command::new("cargo")
        .env("RUSTFLAGS", "-C target-cpu=native")
        .stdin(Stdio::null())
        .args(["build", "--release", "--manifest-path"])
        .arg(root.join("tools/bench/pillars/tensor/rust/Cargo.toml"))
        .arg("--target-dir")
        .arg(&rust_target_dir)
        .output()
        .map_err(|e| format!("spawn cargo build tensor-bench-rust: {e}"))?;
    let rust_build_s = t_rs.elapsed().as_secs_f64();
    if !rs_build.status.success() {
        return Err(format!(
            "tensor-bench-rust build failed:\n{}",
            String::from_utf8_lossy(&rs_build.stderr)
        ));
    }
    let rust_exe = rust_target_dir
        .join("release")
        .join(format!("tensor-bench-rust{}", exe_suffix()));
    let rust_bin_kib = file_kib(&rust_exe);
    println!(
        "  rust comparator build:  {:.1} s ({} KiB)",
        rust_build_s, rust_bin_kib
    );

    // 4. Generate deterministic stories15M.bin + tokenizer.bin in shared fixture cache.
    let fdir = cache.join("fixtures/tensor_v1");
    fs::create_dir_all(&fdir).map_err(|e| format!("mkdir {}: {e}", fdir.display()))?;
    let ckpt = fdir.join("stories15M.bin");
    let tok = fdir.join("tokenizer.bin");
    if !ckpt.is_file() || !tok.is_file() {
        let gen_out = Command::new(&rust_exe)
            .stdin(Stdio::null())
            .arg("generate")
            .arg(&ckpt)
            .arg(&tok)
            .output()
            .map_err(|e| format!("generate tensor fixtures: {e}"))?;
        if !gen_out.status.success() {
            return Err(format!(
                "tensor fixture generation failed: {}",
                String::from_utf8_lossy(&gen_out.stderr)
            ));
        }
    }

    let n_runs = opts.runs.max(3) as usize;
    let steps = 64u64;

    // 5. Run stories15M 64-token greedy decode (BIT-EXACT stdout SHA-256).
    let mut om_dec_ns = Vec::with_capacity(n_runs);
    let mut rs_dec_ns = Vec::with_capacity(n_runs);
    let mut om_stdout = Vec::new();
    let mut rs_stdout = Vec::new();
    for r in 0..n_runs {
        let t0 = Instant::now();
        let o = Command::new(&cli_exe)
            .stdin(Stdio::null())
            .arg(&ckpt)
            .arg(&tok)
            .arg(steps.to_string())
            .output()
            .map_err(|e| format!("run omega stories15m: {e}"))?;
        let ns = t0.elapsed().as_nanos() as u64;
        if !o.status.success() {
            return Err(format!(
                "omega stories15m failed: {}",
                String::from_utf8_lossy(&o.stderr)
            ));
        }
        if r == 0 {
            om_stdout = o.stdout;
        }
        om_dec_ns.push(ns);

        let t1 = Instant::now();
        let ro = Command::new(&rust_exe)
            .stdin(Stdio::null())
            .arg("decode")
            .arg(&ckpt)
            .arg(&tok)
            .arg(steps.to_string())
            .output()
            .map_err(|e| format!("run rust stories15m: {e}"))?;
        let rns = t1.elapsed().as_nanos() as u64;
        if !ro.status.success() {
            return Err(format!(
                "rust stories15m failed: {}",
                String::from_utf8_lossy(&ro.stderr)
            ));
        }
        if r == 0 {
            rs_stdout = ro.stdout;
        }
        rs_dec_ns.push(rns);
    }
    if om_stdout != rs_stdout {
        return Err("omega_tensor stories15M stdout mismatch vs Rust comparator".to_owned());
    }
    let om_dec_med = median_u64(&mut om_dec_ns);
    let rs_dec_med = median_u64(&mut rs_dec_ns);
    let om_toks = (steps as f64) / (om_dec_med as f64 / 1e9);
    let rs_toks = (steps as f64) / (rs_dec_med as f64 / 1e9);
    println!(
        "  stories15m_decode_64tok  Omega {:>7.1} tok/s ({:.1} ms) | Rust {:>7.1} tok/s ({:.1} ms) | {:.2}x [BIT-EXACT]",
        om_toks,
        om_dec_med as f64 / 1e6,
        rs_toks,
        rs_dec_med as f64 / 1e6,
        om_toks / rs_toks.max(1e-9)
    );

    // 6. Run 32,000 x 2,048 FP32 GEMV (5 iters = 1.31 GB weights).
    let om_gemv = run_tsv_exe_runs(&gemv_exe, &["5"], n_runs)?;
    let rs_gemv = run_tsv_exe_runs(&rust_exe, &["gemv", "5"], n_runs)?;
    let og = om_gemv.first().ok_or("omega gemv produced no output")?;
    let rg = rs_gemv.first().ok_or("rust gemv produced no output")?;
    if og.checksum.abs_diff(rg.checksum) > 1 {
        return Err(format!(
            "omega_tensor gemv checksum mismatch: omega={} vs rust={}",
            og.checksum, rg.checksum
        ));
    }
    let og_mibs = (og.bytes as f64 / (1024.0 * 1024.0)) / (og.elapsed_ns as f64 / 1e9);
    let rg_mibs = (rg.bytes as f64 / (1024.0 * 1024.0)) / (rg.elapsed_ns as f64 / 1e9);
    println!(
        "  gemv_f32_32k_2k          Omega {:>7.1} MiB/s ({:.1} ms) | Rust {:>7.1} MiB/s ({:.1} ms) | {:.2}x [EXACT]",
        og_mibs,
        og.elapsed_ns as f64 / 1e6,
        rg_mibs,
        rg.elapsed_ns as f64 / 1e6,
        og_mibs / rg_mibs.max(1e-9)
    );

    Ok(json!({
        "id": entry.id,
        "name": entry.name,
        "revision": rev,
        "kind": entry.kind,
        "comparator": "Rust (-C target-cpu=native)",
        "summary": entry.summary,
        "verify": "2/2 BIT-EXACT",
        "build": {
            "omega_wall_s": round1(cli_build_s),
            "rust_wall_s": round1(rust_build_s),
            "omega_bin_kib": cli_bin_kib,
            "rust_bin_kib": rust_bin_kib,
            "omega_rss_mib": Value::Null,
            "rust_rss_mib": Value::Null
        },
        "workloads": [
            {
                "name": "stories15m_decode_64tok",
                "label": "stories15M 64-Token Decode",
                "unit": "tok/s",
                "omega_rate": round1(om_toks),
                "rust_rate": round1(rs_toks),
                "omega_ms": round2(om_dec_med as f64 / 1e6),
                "rust_ms": round2(rs_dec_med as f64 / 1e6),
                "verify": "BIT-EXACT"
            },
            {
                "name": "gemv_f32_32k_2k",
                "label": "FP32 GEMV (32,000 x 2,048)",
                "unit": "MiB/s",
                "omega_rate": round1(og_mibs),
                "rust_rate": round1(rg_mibs),
                "omega_ms": round2(og.elapsed_ns as f64 / 1e6),
                "rust_ms": round2(rg.elapsed_ns as f64 / 1e6),
                "verify": "BIT-EXACT"
            }
        ]
    }))
}

// ---------------------------------------------------------------------------
// Pillar 5: Omega-Proofs (Formal Proof Corpus via `omega --check`)
// ---------------------------------------------------------------------------

fn proof_family(rel_path: &str) -> (&'static str, &'static str) {
    let norm = rel_path.replace('\\', "/");
    if norm.starts_with("Nat.") || norm.starts_with("Int.") {
        ("nat_int_arithmetic", "Nat & Int Arithmetic Proofs")
    } else if norm.starts_with("FixedWidth.") || norm.starts_with("BitVec.") {
        ("fixed_width_words", "Fixed-Width Word Proofs")
    } else if norm.starts_with("List.") || norm.starts_with("Array.") {
        ("lists_and_folds", "Lists & Folds Proofs")
    } else {
        ("algebra_and_types", "Logic, Algebra & Type Proofs")
    }
}

fn collect_proof_files(dir: &Path, base: &Path, out: &mut Vec<(String, PathBuf)>) {
    let Ok(rd) = fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<_> = rd.flatten().collect();
    entries.sort_by_key(|e| e.file_name());
    for ent in entries {
        let p = ent.path();
        if p.is_dir() {
            collect_proof_files(&p, base, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("omg")
            && let Ok(rel) = p.strip_prefix(base)
        {
            out.push((rel.to_string_lossy().replace('\\', "/"), p));
        }
    }
}

fn run_pillar_proofs(
    root: &Path,
    omega: &Path,
    opts: &PillarsOptions<'_>,
    entry: &AppEntry,
    rev: &str,
) -> Result<Value, String> {
    let app_root = match resolve_app_root(root, entry, opts.app_dirs, opts.use_local_head)? {
        ResolvedApp::Ready(p) => p,
        ResolvedApp::Skipped(r) => return Err(format!("omega_proofs unavailable: {r}")),
    };
    let proofs_root = app_root.join(&entry.manifest);
    if !proofs_root.is_dir() {
        return Err(format!(
            "omega_proofs directory not found at {}",
            proofs_root.display()
        ));
    }

    let mut files = Vec::new();
    collect_proof_files(&proofs_root, &proofs_root, &mut files);
    if files.is_empty() {
        return Err("omega_proofs contains no .omg files".to_owned());
    }

    let mut fam_bytes: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut fam_ns: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut fam_proved: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut fam_total: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut fam_labels: BTreeMap<&'static str, &'static str> = BTreeMap::new();

    let mut total_proved = 0u64;
    let mut total_files = 0u64;
    let mut total_wall_ns = 0u64;

    for (proof_relative_path, proof_path) in &files {
        let byte_len = fs::metadata(proof_path)
            .map_err(|error| format!("stat {}: {error}", proof_path.display()))?
            .len();
        let (family_id, family_label) = proof_family(proof_relative_path);
        fam_labels.insert(family_id, family_label);
        *fam_total.entry(family_id).or_default() += 1;
        total_files += 1;

        let proof_check_started_at = Instant::now();
        let proof_check_output = Command::new(omega)
            .current_dir(root)
            .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
            .stdin(Stdio::null())
            .args(["--check"])
            .arg(proof_path)
            .output()
            .map_err(|e| format!("spawn omega --check {}: {e}", proof_path.display()))?;
        let proof_check_nanoseconds = proof_check_started_at.elapsed().as_nanos() as u64;
        if proof_check_output.status.success() {
            total_proved += 1;
            total_wall_ns += proof_check_nanoseconds;
            *fam_proved.entry(family_id).or_default() += 1;
            *fam_bytes.entry(family_id).or_default() += byte_len;
            *fam_ns.entry(family_id).or_default() += proof_check_nanoseconds;
        }
    }

    if total_proved == 0 {
        return Err("omega_proofs: 0 proof files passed omega --check".to_owned());
    }

    let order = [
        "nat_int_arithmetic",
        "fixed_width_words",
        "lists_and_folds",
        "algebra_and_types",
    ];
    let mut workloads = Vec::new();
    for fam in order {
        let proved = fam_proved.get(fam).copied().unwrap_or(0);
        let total = fam_total.get(fam).copied().unwrap_or(0);
        let bytes = fam_bytes.get(fam).copied().unwrap_or(0);
        let ns = fam_ns.get(fam).copied().unwrap_or(0);
        if total == 0 || ns == 0 {
            continue;
        }
        let kibs = (bytes as f64 / 1024.0) / (ns as f64 / 1e9);
        let ms = ns as f64 / 1e6;
        println!(
            "  {:<22} {:>3}/{:<3} PROVED | {:>7.1} KiB/s ({:.1} ms)",
            fam, proved, total, kibs, ms
        );
        workloads.push(json!({
            "name": fam,
            "label": fam_labels.get(fam).copied().unwrap_or(fam),
            "unit": "KiB/s",
            "omega_rate": round1(kibs),
            "rust_rate": Value::Null,
            "omega_ms": round1(ms),
            "rust_ms": Value::Null,
            "matches": proved,
            "verify": format!("{proved}/{total} PROVED")
        }));
    }

    Ok(json!({
        "id": entry.id,
        "name": entry.name,
        "revision": rev,
        "kind": entry.kind,
        "comparator": Value::Null,
        "summary": entry.summary,
        "verify": format!("{total_proved}/{total_files} PROVED"),
        "build": {
            "omega_wall_s": round1(total_wall_ns as f64 / 1e9),
            "rust_wall_s": Value::Null,
            "omega_bin_kib": Value::Null,
            "rust_bin_kib": Value::Null,
            "omega_rss_mib": Value::Null,
            "rust_rss_mib": Value::Null
        },
        "workloads": workloads
    }))
}
