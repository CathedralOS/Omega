/*
Support module for `bench`: parses `# omega-bench-results/1` TSVs and host
dashboard JSONs and evaluates compile wall-time, peak-RSS, and
`scale_files`/`scale_joins` 16x/1x scaling regression ceilings for
`cargo xtask bench gate`.
*/

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use serde_json::Value;

#[derive(Debug, Clone, PartialEq)]
pub(super) struct WorkloadMetric {
    pub(super) status: String, // `"PASS"` or failure status; non-PASS candidates always fail the gate.
    pub(super) wall_ms: f64,   // Median compile wall time in milliseconds.
    pub(super) rss_mib: f64,   // Peak RSS in MiB (0.0 when unmeasured).
}

#[derive(Debug, Clone)]
pub(super) struct GateConfig {
    pub(super) max_wall_pct: f64, // Maximum allowed wall-time increase (%) once `min_wall_ms` is met.
    pub(super) max_rss_pct: f64,  // Maximum allowed peak-RSS increase (%).
    pub(super) min_wall_ms: f64, // Sub-threshold workloads skip the wall-% gate to avoid timer jitter.
    pub(super) check_scaling: bool, // When true, enforce `max_scaling_ratio` on `scale_files`/`scale_joins` 16x/1x.
    pub(super) max_scaling_ratio: f64, // Upper bound on `wall_16x / wall_1x` (or 1.25x baseline if already above).
    pub(super) only: Option<String>,
}

impl Default for GateConfig {
    fn default() -> Self {
        Self {
            max_wall_pct: 15.0,
            max_rss_pct: 20.0,
            min_wall_ms: 5.0,
            check_scaling: true,
            max_scaling_ratio: 5.0,
            only: None,
        }
    }
}

#[derive(Debug, Clone)]
pub(super) struct GateReport {
    pub(super) table: String,
    pub(super) failures: Vec<String>,
    pub(super) compared_count: usize,
}

pub(super) fn parse_bench_tsv(text: &str) -> Result<BTreeMap<String, WorkloadMetric>, String> {
    let mut saw_header = false;
    let mut rows = BTreeMap::new();
    for (line_idx, raw) in text.lines().enumerate() {
        let line = raw.trim_end_matches('\r');
        if line.is_empty() {
            continue;
        }
        if line.starts_with('#') {
            if line.contains("omega-bench-results/1") {
                saw_header = true;
            }
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.first().copied() != Some("W") {
            continue;
        }
        if cols.len() < 9 {
            return Err(format!(
                "TSV line {}: expected at least 9 columns in W row, got {}",
                line_idx + 1,
                cols.len()
            ));
        }
        let name = cols[1].trim();
        let status = cols[5].trim();
        let wall_ns: u64 = cols[6].trim().parse().map_err(|e| {
            format!(
                "TSV line {} (`{name}`): invalid wall_ns `{}`: {e}",
                line_idx + 1,
                cols[6]
            )
        })?;
        let rss_bytes: u64 = cols[8].trim().parse().map_err(|e| {
            format!(
                "TSV line {} (`{name}`): invalid rss_bytes `{}`: {e}",
                line_idx + 1,
                cols[8]
            )
        })?;
        if rows
            .insert(
                name.to_owned(),
                WorkloadMetric {
                    status: status.to_owned(),
                    wall_ms: wall_ns as f64 / 1_000_000.0,
                    rss_mib: rss_bytes as f64 / 1_048_576.0,
                },
            )
            .is_some()
        {
            return Err(format!(
                "TSV line {}: duplicate workload `{name}`",
                line_idx + 1
            ));
        }
    }
    if !saw_header && rows.is_empty() {
        return Err("missing `# omega-bench-results/1` header and W rows".to_owned());
    }
    if rows.is_empty() {
        return Err("TSV contains no W workload rows".to_owned());
    }
    Ok(rows)
}

pub(super) fn parse_host_json(
    text: &str,
    profile_id: &str,
) -> Result<BTreeMap<String, WorkloadMetric>, String> {
    let host_document: Value =
        serde_json::from_str(text).map_err(|e| format!("parse JSON: {e}"))?;
    let profiles = host_document
        .get("profiles")
        .and_then(Value::as_array)
        .ok_or("host JSON missing `profiles` array")?;
    let profile = profiles
        .iter()
        .find(|profile_entry| profile_entry.get("id").and_then(Value::as_str) == Some(profile_id))
        .ok_or_else(|| format!("host JSON has no profile with id `{profile_id}`"))?;
    let workloads = profile
        .get("compile")
        .and_then(|compile_section| compile_section.get("workloads"))
        .and_then(Value::as_array)
        .ok_or_else(|| format!("profile `{profile_id}` missing `compile.workloads` array"))?;

    let mut workload_metrics = BTreeMap::new();
    for workload_entry in workloads {
        let name = workload_entry
            .get("name")
            .and_then(Value::as_str)
            .ok_or("workload entry missing string `name`")?;
        let status = workload_entry
            .get("status")
            .and_then(Value::as_str)
            .unwrap_or("FAIL");
        let wall_ms = workload_entry
            .get("wall_ms")
            .and_then(Value::as_f64)
            .unwrap_or(0.0);
        let rss_mib = workload_entry
            .get("rss_mib")
            .and_then(Value::as_f64)
            .unwrap_or(0.0);
        workload_metrics.insert(
            name.to_owned(),
            WorkloadMetric {
                status: status.to_owned(),
                wall_ms,
                rss_mib,
            },
        );
    }
    if workload_metrics.is_empty() {
        return Err(format!("profile `{profile_id}` has no compile workloads"));
    }
    Ok(workload_metrics)
}

pub(super) fn load_metrics(
    path: &Path,
    profile_id: &str,
) -> Result<BTreeMap<String, WorkloadMetric>, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    if path.extension().and_then(|e| e.to_str()) == Some("json")
        || raw.trim_start().starts_with('{')
    {
        parse_host_json(&raw, profile_id).map_err(|e| format!("{}: {e}", path.display()))
    } else {
        parse_bench_tsv(&raw).map_err(|e| format!("{}: {e}", path.display()))
    }
}

fn pct_delta(baseline: f64, candidate: f64) -> Option<f64> {
    if baseline > 0.0 && baseline.is_finite() && candidate.is_finite() {
        Some((candidate - baseline) / baseline * 100.0)
    } else {
        None
    }
}

fn format_pct(percentage: Option<f64>) -> String {
    match percentage {
        Some(value) => format!("{value:+.1}%"),
        None => "n/a".to_owned(),
    }
}

fn matches_only(name: &str, only: Option<&str>) -> bool {
    match only {
        None => true,
        Some(filter) => name == filter || name.starts_with(&format!("{filter}_")),
    }
}

pub(super) fn evaluate_gate(
    baseline: &BTreeMap<String, WorkloadMetric>,
    candidate: &BTreeMap<String, WorkloadMetric>,
    cfg: &GateConfig,
) -> Result<GateReport, String> {
    let mut table = String::new();
    let _ = writeln!(
        table,
        "{:<20} {:>9} {:>9} {:>8} {:>10} {:>10} {:>8}  verdict",
        "workload", "base_ms", "cand_ms", "wall%", "base_rss", "cand_rss", "rss%"
    );
    let _ = writeln!(table, "{}", "-".repeat(94));

    let mut failures = Vec::new();
    let mut compared_count = 0usize;

    for (name, cand) in candidate {
        if !matches_only(name, cfg.only.as_deref()) {
            continue;
        }
        if cand.status != "PASS" {
            let reason = format!("candidate workload `{name}` status is `{}`", cand.status);
            failures.push(reason.clone());
            let _ = writeln!(
                table,
                "{:<20} {:>9} {:>9.1} {:>8} {:>10} {:>9.1}M {:>8}  FAIL ({})",
                name, "-", cand.wall_ms, "n/a", "-", cand.rss_mib, "n/a", cand.status
            );
            continue;
        }
        let Some(base) = baseline.get(name) else {
            continue;
        };
        compared_count += 1;
        if base.status != "PASS" {
            let _ = writeln!(
                table,
                "{:<20} {:>9} {:>9.1} {:>8} {:>10} {:>9.1}M {:>8}  PASS (base {})",
                name, "-", cand.wall_ms, "n/a", "-", cand.rss_mib, "n/a", base.status
            );
            continue;
        }

        let wall_pct = pct_delta(base.wall_ms, cand.wall_ms);
        let rss_pct = if base.rss_mib > 0.0 && cand.rss_mib > 0.0 {
            pct_delta(base.rss_mib, cand.rss_mib)
        } else {
            None
        };

        let mut row_reasons = Vec::new();
        if let Some(wp) = wall_pct
            && (base.wall_ms >= cfg.min_wall_ms || cand.wall_ms >= cfg.min_wall_ms)
            && wp > cfg.max_wall_pct
        {
            row_reasons.push(format!("wall {wp:+.1}% > +{:.1}%", cfg.max_wall_pct));
        }
        if let Some(rp) = rss_pct
            && rp > cfg.max_rss_pct
        {
            row_reasons.push(format!("rss {rp:+.1}% > +{:.1}%", cfg.max_rss_pct));
        }

        let verdict = if row_reasons.is_empty() {
            "PASS".to_owned()
        } else {
            let joined = row_reasons.join("; ");
            failures.push(format!("{name}: {joined}"));
            format!("FAIL ({joined})")
        };

        let _ = writeln!(
            table,
            "{:<20} {:>9.1} {:>9.1} {:>8} {:>9.1}M {:>9.1}M {:>8}  {}",
            name,
            base.wall_ms,
            cand.wall_ms,
            format_pct(wall_pct),
            base.rss_mib,
            cand.rss_mib,
            format_pct(rss_pct),
            verdict
        );
    }

    if compared_count == 0 && failures.is_empty() {
        return Err(
            "no matching workloads found between baseline and candidate (check --only or file contents)"
                .to_owned(),
        );
    }

    if cfg.check_scaling {
        for family in ["scale_files", "scale_joins"] {
            let k1 = format!("{family}_1x");
            let k16 = format!("{family}_16x");
            if !matches_only(&k16, cfg.only.as_deref()) {
                continue;
            }
            if let (Some(c1), Some(c16)) = (candidate.get(&k1), candidate.get(&k16))
                && c1.status == "PASS"
                && c16.status == "PASS"
                && c1.wall_ms > 0.0
                && c16.wall_ms >= cfg.min_wall_ms
            {
                let cand_ratio = c16.wall_ms / c1.wall_ms;
                let base_ratio = baseline
                    .get(&k1)
                    .zip(baseline.get(&k16))
                    .filter(|(b1, b16)| {
                        b1.status == "PASS" && b16.status == "PASS" && b1.wall_ms > 0.0
                    })
                    .map(|(b1, b16)| b16.wall_ms / b1.wall_ms);
                let regressed = cand_ratio > cfg.max_scaling_ratio
                    && match base_ratio {
                        Some(br) => br <= cfg.max_scaling_ratio || cand_ratio > br * 1.25,
                        None => true,
                    };
                let status_str = if regressed {
                    let msg = format!(
                        "{family}: SUPERLINEAR 16x/1x ratio {cand_ratio:.2}x > {:.2}x (baseline: {})",
                        cfg.max_scaling_ratio,
                        base_ratio.map_or_else(|| "n/a".to_owned(), |r| format!("{r:.2}x"))
                    );
                    failures.push(msg);
                    "FAIL (SUPERLINEAR)"
                } else {
                    "PASS"
                };
                let _ = writeln!(
                    table,
                    "{:<20} {:>9} {:>9} {:>8} {:>10} {:>10} {:>8}  {}",
                    format!("{family} 16x/1x"),
                    base_ratio.map_or_else(|| "-".to_owned(), |r| format!("{r:.2}x")),
                    format!("{cand_ratio:.2}x"),
                    "-",
                    "-",
                    "-",
                    "-",
                    status_str
                );
            }
        }
    }

    Ok(GateReport {
        table,
        failures,
        compared_count,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo_root;

    const SAMPLE_BASE_TSV: &str = "\
# omega-bench-results/1
W\tcompiler_snapshot\twindows_x86_64\tbuild\t3\tPASS\t400000000\t500000000\t314572800\t10\t2\t0\t1\t1\t4
W\tproof_heavy\twindows_x86_64\tbuild\t3\tPASS\t200000000\t250000000\t209715200\t50\t8\t0\t2\t1\t4
W\tscale_files_1x\twindows_x86_64\tbuild\t3\tPASS\t20000000\t20000000\t104857600\t1\t0\t0\t0\t0\t1
W\tscale_files_16x\twindows_x86_64\tbuild\t3\tPASS\t60000000\t60000000\t125829120\t16\t0\t0\t0\t0\t16
";

    #[test]
    fn gate_passes_when_within_wall_rss_and_scaling_ceilings() {
        let base = parse_bench_tsv(SAMPLE_BASE_TSV).unwrap();
        let cand_tsv = "\
# omega-bench-results/1
W\tcompiler_snapshot\twindows_x86_64\tbuild\t3\tPASS\t420000000\t510000000\t330301440\t10\t2\t0\t1\t1\t4
W\tproof_heavy\twindows_x86_64\tbuild\t3\tPASS\t190000000\t240000000\t209715200\t50\t8\t0\t2\t1\t4
W\tscale_files_1x\twindows_x86_64\tbuild\t3\tPASS\t20000000\t20000000\t104857600\t1\t0\t0\t0\t0\t1
W\tscale_files_16x\twindows_x86_64\tbuild\t3\tPASS\t64000000\t64000000\t125829120\t16\t0\t0\t0\t0\t16
";
        let cand = parse_bench_tsv(cand_tsv).unwrap();
        let report = evaluate_gate(&base, &cand, &GateConfig::default()).unwrap();
        assert!(report.failures.is_empty(), "{}", report.table);
        assert_eq!(report.compared_count, 4);
    }

    #[test]
    fn gate_rejects_wall_rss_and_superlinear_regressions() {
        let base = parse_bench_tsv(SAMPLE_BASE_TSV).unwrap();
        let cand_tsv = "\
# omega-bench-results/1
W\tcompiler_snapshot\twindows_x86_64\tbuild\t3\tPASS\t520000000\t600000000\t314572800\t10\t2\t0\t1\t1\t4
W\tproof_heavy\twindows_x86_64\tbuild\t3\tPASS\t205000000\t250000000\t314572800\t50\t8\t0\t2\t1\t4
W\tscale_files_1x\twindows_x86_64\tbuild\t3\tPASS\t20000000\t20000000\t104857600\t1\t0\t0\t0\t0\t1
W\tscale_files_16x\twindows_x86_64\tbuild\t3\tPASS\t140000000\t140000000\t125829120\t16\t0\t0\t0\t0\t16
";
        let cand = parse_bench_tsv(cand_tsv).unwrap();
        let report = evaluate_gate(&base, &cand, &GateConfig::default()).unwrap();
        assert!(
            report
                .failures
                .iter()
                .any(|f| f.contains("compiler_snapshot") && f.contains("wall +30.0%")),
            "{:?}",
            report.failures
        );
        assert!(
            report
                .failures
                .iter()
                .any(|f| f.contains("proof_heavy") && f.contains("rss +50.0%")),
            "{:?}",
            report.failures
        );
        assert!(
            report
                .failures
                .iter()
                .any(|f| f.contains("scale_files") && f.contains("SUPERLINEAR")),
            "{:?}",
            report.failures
        );
    }

    #[test]
    fn gate_ignores_sub_threshold_wall_noise_and_rejects_failed_workloads() {
        let mut base = BTreeMap::new();
        base.insert(
            "tiny".to_owned(),
            WorkloadMetric {
                status: "PASS".to_owned(),
                wall_ms: 1.0,
                rss_mib: 50.0,
            },
        );
        let mut cand = BTreeMap::new();
        cand.insert(
            "tiny".to_owned(),
            WorkloadMetric {
                status: "PASS".to_owned(),
                wall_ms: 2.0,
                rss_mib: 50.0,
            },
        );
        let report = evaluate_gate(&base, &cand, &GateConfig::default()).unwrap();
        assert!(report.failures.is_empty(), "{:?}", report.failures);

        cand.get_mut("tiny").unwrap().status = "FAIL".to_owned();
        let failed = evaluate_gate(&base, &cand, &GateConfig::default()).unwrap();
        assert_eq!(failed.failures.len(), 1);
    }

    #[test]
    fn host_json_loads_real_committed_scorecard_for_self_gate() {
        let root = repo_root().expect("repo root");
        let path = root.join("wiki/benchmarks/data/windows_x86_64--intel-i9-12900k-16c-128g.json");
        let metrics = load_metrics(&path, "omega-in-rust").expect("parse committed host JSON");
        assert!(metrics.contains_key("floor"));
        let report = evaluate_gate(&metrics, &metrics, &GateConfig::default()).unwrap();
        assert!(report.failures.is_empty(), "{}", report.table);
    }
}
