#!/usr/bin/env python3
"""Collect Omega suite/v1, runtime/v1, and app benchmark results into wiki/benchmarks/data/*.json.

Parses every Psi (00..07) and Native (00..15) pipeline stage from `# omega-bench-results/1`
TSV files and every runtime kernel from `# omega-runtime-bench-results/1`, updates the
selected compiler profile in place, and upserts the matching revision point in `history[]`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import Any

PSI_STAGE_KEYS = [
    "psi00_lex",
    "psi01_parse",
    "psi02_resolve",
    "psi03_type",
    "psi04_prepare",
    "psi05_lower",
    "psi06_check",
    "psi07_publish",
]

NATIVE_STAGE_KEYS = [
    "nat00_admit",
    "nat01_bind",
    "nat02_lower",
    "nat04_legalize",
    "nat05_select",
    "nat06_optimize",
    "nat07_allocate",
    "nat08_regalloc",
    "nat09_prepare",
    "nat11_encode",
    "nat12_layout",
    "nat13_place",
    "nat14_objects",
    "nat15_link",
]


def map_stage_key(stage_name: str) -> tuple[str, str] | None:
    """Map a raw `# omega-bench-results/1` stage label to (group, key)."""
    if stage_name.startswith("Psi 00:"):
        return ("psi", "psi00_lex")
    if stage_name.startswith("Psi 01:"):
        return ("psi", "psi01_parse")
    if stage_name.startswith("Psi 02:"):
        return ("psi", "psi02_resolve")
    if stage_name.startswith("Psi 03:"):
        return ("psi", "psi03_type")
    if stage_name.startswith("typed-source-preparation:") or stage_name.startswith("Psi 04:"):
        return ("psi", "psi04_prepare")
    if stage_name.startswith("Psi 05:"):
        return ("psi", "psi05_lower")
    if stage_name.startswith("Psi 06:"):
        return ("psi", "psi06_check")
    if stage_name.startswith("terminal-production/publication:") or stage_name.startswith("Psi 07:"):
        return ("psi", "psi07_publish")

    if stage_name.startswith("Native 00"):
        return ("native", "nat00_admit")
    if stage_name.startswith("Native 01"):
        return ("native", "nat01_bind")
    if stage_name.startswith("Native 02"):
        return ("native", "nat02_lower")
    if stage_name.startswith("Native 04"):
        return ("native", "nat04_legalize")
    if stage_name.startswith("Native 05"):
        return ("native", "nat05_select")
    if stage_name.startswith("Native 06"):
        return ("native", "nat06_optimize")
    if stage_name.startswith("Native 07"):
        return ("native", "nat07_allocate")
    if stage_name.startswith("Native 08"):
        return ("native", "nat08_regalloc")
    if stage_name.startswith("Native 09"):
        return ("native", "nat09_prepare")
    if stage_name.startswith("Native 11"):
        return ("native", "nat11_encode")
    if stage_name.startswith("Native 12"):
        return ("native", "nat12_layout")
    if stage_name.startswith("Native 13"):
        return ("native", "nat13_place")
    if stage_name.startswith("Native 14"):
        return ("native", "nat14_objects")
    if stage_name.startswith("Native 15"):
        return ("native", "nat15_link")
    return None


def parse_compile_tsv(path: Path) -> dict[str, Any]:
    workloads: list[dict[str, Any]] = []
    by_name: dict[str, dict[str, Any]] = {}
    has_native: dict[str, bool] = {}
    stage_accum: dict[str, dict[str, dict[str, Any]]] = {}

    for raw in path.read_text().splitlines():
        if not raw or raw.startswith("#"):
            continue
        cols = raw.split("\t")
        kind = cols[0]
        if kind == "W":
            name = cols[1]
            status = cols[5]
            wall_ns = int(cols[6])
            cpu_ns = int(cols[7])
            rss_bytes = int(cols[8])
            entry: dict[str, Any] = {
                "name": name,
                "status": status,
                "wall_ms": round(wall_ns / 1e6, 1) if status == "PASS" else None,
                "cpu_ms": round(cpu_ns / 1e6, 1) if status == "PASS" else None,
                "rss_mib": round(rss_bytes / (1024 * 1024), 1) if status == "PASS" else None,
                "bin_kib": None,
                "psi_stages": {k: 0.0 for k in PSI_STAGE_KEYS} if status == "PASS" else None,
                "native_stages": {k: 0.0 for k in NATIVE_STAGE_KEYS} if status == "PASS" else None,
                "stage_metrics": {} if status == "PASS" else None,
            }
            workloads.append(entry)
            by_name[name] = entry
            has_native[name] = False
            stage_accum[name] = {}
        elif kind == "S":
            name = cols[1]
            scope = cols[2]
            stage_name = cols[3]
            elapsed_us = int(cols[4])
            in_units = int(cols[6]) if len(cols) > 6 and cols[6].isdigit() else None
            in_kind = cols[7] if len(cols) > 7 and cols[7] != "-" else None
            out_units = int(cols[8]) if len(cols) > 8 and cols[8].isdigit() else None
            out_kind = cols[9] if len(cols) > 9 and cols[9] != "-" else None
            entry = by_name.get(name)
            if not entry or entry["status"] != "PASS":
                continue
            if "ExecutableImage" in stage_name and out_units is not None:
                entry["bin_kib"] = round(out_units / 1024.0, 1)
            mapped = map_stage_key(stage_name)
            if not mapped:
                continue
            group, key = mapped
            if group == "psi":
                entry["psi_stages"][key] = round(entry["psi_stages"][key] + elapsed_us / 1000.0, 2)
            else:
                has_native[name] = True
                entry["native_stages"][key] = round(entry["native_stages"][key] + elapsed_us / 1000.0, 2)

            acc = stage_accum[name].get(key)
            if acc is None:
                acc = {
                    "elapsed_us": elapsed_us,
                    "scopes": {scope},
                    "in_units": in_units,
                    "in_kind": in_kind,
                    "out_units": out_units,
                    "out_kind": out_kind,
                }
                stage_accum[name][key] = acc
            else:
                acc["elapsed_us"] += elapsed_us
                if scope not in acc["scopes"]:
                    # Distinct scopes (e.g. Build + Dependency Builds) process disjoint files -> sum.
                    acc["scopes"].add(scope)
                    if in_units is not None and in_kind == acc["in_kind"]:
                        acc["in_units"] = (acc["in_units"] or 0) + in_units
                    elif acc["in_units"] is None and in_units is not None:
                        acc["in_units"] = in_units
                        acc["in_kind"] = in_kind
                    if out_units is not None and out_kind == acc["out_kind"]:
                        acc["out_units"] = (acc["out_units"] or 0) + out_units
                    elif acc["out_units"] is None and out_units is not None:
                        acc["out_units"] = out_units
                        acc["out_kind"] = out_kind
                else:
                    # Same-scope sub-steps (e.g. Native 00/01/02/15): keep first input, latest output.
                    if acc["in_units"] is None and in_units is not None:
                        acc["in_units"] = in_units
                        acc["in_kind"] = in_kind
                    if out_units is not None:
                        acc["out_units"] = out_units
                        acc["out_kind"] = out_kind

    for w in workloads:
        if w["status"] == "PASS":
            for k in PSI_STAGE_KEYS:
                w["psi_stages"][k] = round(w["psi_stages"][k], 1)
            if not has_native.get(w["name"], False):
                w["native_stages"] = None
            else:
                for k in NATIVE_STAGE_KEYS:
                    w["native_stages"][k] = round(w["native_stages"][k], 1)
            metrics: dict[str, Any] = {}
            for k, acc in stage_accum[w["name"]].items():
                us = acc["elapsed_us"]
                in_u = acc["in_units"]
                rate = round(in_u / (us / 1e6), 1) if (in_u is not None and in_u > 0 and us > 0) else None
                metrics[k] = {
                    "ms": round(us / 1000.0, 2),
                    "in_units": in_u,
                    "in_kind": acc["in_kind"],
                    "out_units": acc["out_units"],
                    "out_kind": acc["out_kind"],
                    "rate": rate,
                }
            w["stage_metrics"] = metrics

    passed = sum(1 for w in workloads if w["status"] == "PASS")
    return {
        "passed": passed,
        "total": len(workloads),
        "workloads": workloads,
    }


def parse_runtime_tsv(path: Path) -> dict[str, Any]:
    rows: dict[str, dict[str, Any]] = {}
    passed = 0
    total = 0
    for raw in path.read_text().splitlines():
        if not raw or raw.startswith("#"):
            continue
        cols = raw.split("\t")
        if cols[0] != "R":
            continue
        total += 1
        name = cols[1]
        status = cols[2]
        if status == "PASS":
            passed += 1
        verify = cols[3]
        work_units = int(cols[6])
        tokens = int(cols[8])
        kernel_ns = int(cols[10])
        rss_bytes = int(cols[13])
        bin_bytes = int(cols[14])
        rows[name] = {
            "name": name,
            "status": status,
            "verify": verify,
            "work_units": work_units,
            "tokens": tokens,
            "kernel_ns": kernel_ns,
            "rss_bytes": rss_bytes,
            "bin_bytes": bin_bytes,
        }

    lexer: dict[str, Any] | None = None
    om_lex = rows.get("omega_lexer")
    rs_lex = rows.get("rust_psi00_lexer")
    if om_lex and om_lex["kernel_ns"] > 0:
        sec = om_lex["kernel_ns"] / 1e9
        lexer = {
            "omega_mibs": round((om_lex["work_units"] / (1024 * 1024)) / sec, 1),
            "omega_mtok_s": round((om_lex["tokens"] / 1e6) / sec, 1),
            "omega_ms": round(om_lex["kernel_ns"] / 1e6, 1),
            "omega_rss_mib": round(om_lex["rss_bytes"] / (1024 * 1024), 1),
            "omega_bin_kib": round(om_lex["bin_bytes"] / 1024.0, 1),
            "verify": om_lex["verify"],
        }
        if rs_lex and rs_lex["kernel_ns"] > 0:
            rsec = rs_lex["kernel_ns"] / 1e9
            lexer["rust_mibs"] = round((rs_lex["work_units"] / (1024 * 1024)) / rsec, 1)
            lexer["rust_mtok_s"] = round((rs_lex["tokens"] / 1e6) / rsec, 1)
            lexer["rust_ms"] = round(rs_lex["kernel_ns"] / 1e6, 1)
            lexer["rust_rss_mib"] = round(rs_lex["rss_bytes"] / (1024 * 1024), 1)
            if rs_lex["bin_bytes"] > 0:
                lexer["rust_bin_kib"] = round(rs_lex["bin_bytes"] / 1024.0, 1)

    kernel_order = ["call_heavy", "simd", "prism_dsp", "aggregate_memory", "numerical"]
    kernels: list[dict[str, Any]] = []
    for kname in kernel_order:
        r = rows.get(kname)
        if not r or r["kernel_ns"] <= 0:
            continue
        sec = r["kernel_ns"] / 1e9
        kernels.append({
            "name": kname,
            "rate": round((r["work_units"] / 1e6) / sec, 1),
            "unit": "M/s",
            "ms": round(r["kernel_ns"] / 1e6, 1),
            "bin_kib": round(r["bin_bytes"] / 1024.0, 1),
            "verify": r["verify"],
        })

    return {
        "passed": passed,
        "total": total,
        "lexer": lexer,
        "kernels": kernels,
    }


def build_lexer_app_card(rt: dict[str, Any]) -> dict[str, Any] | None:
    lex = rt.get("lexer")
    if not lex or lex.get("rust_mibs") is None:
        return None
    return {
        "id": "omega_lexer",
        "name": "Omega Lexer",
        "comparator": "Rust Psi 00",
        "summary": "source/subsystems/source/lexer.omg on frozen corpus",
        "verify": "EXACT TOKENS",
        "build": {
            "omega_bin_kib": lex["omega_bin_kib"],
            "rust_bin_kib": lex.get("rust_bin_kib"),
            "omega_rss_mib": lex["omega_rss_mib"],
            "rust_rss_mib": lex["rust_rss_mib"],
        },
        "workloads": [
            {
                "name": "byte_throughput",
                "label": "Byte Throughput",
                "unit": "MiB/s",
                "omega_rate": lex["omega_mibs"],
                "rust_rate": lex["rust_mibs"],
                "omega_ms": lex["omega_ms"],
                "rust_ms": lex["rust_ms"],
                "verify": lex["verify"],
            },
            {
                "name": "token_throughput",
                "label": "Token Rate",
                "unit": "M tok/s",
                "omega_rate": lex["omega_mtok_s"],
                "rust_rate": lex["rust_mtok_s"],
                "omega_ms": lex["omega_ms"],
                "rust_ms": lex["rust_ms"],
                "verify": lex["verify"],
            },
        ],
    }


def build_history_entry(
    date: str,
    revision: str,
    profile_id: str,
    build_wall_s: float | None,
    compile_data: dict[str, Any] | None,
    runtime_data: dict[str, Any] | None,
    apps: list[dict[str, Any]] | None,
) -> dict[str, Any]:
    """Build a compact history[] snapshot including per-stage, RSS, binary size, and app data."""
    workloads = (compile_data or {}).get("workloads") or []
    passing = [w for w in workloads if w.get("status") == "PASS"]
    w_map = {w["name"]: w["wall_ms"] for w in passing if w.get("wall_ms") is not None}
    rss_map = {w["name"]: w["rss_mib"] for w in passing if w.get("rss_mib") is not None}
    peak_rss = max(rss_map.values()) if rss_map else None

    rt = runtime_data or {}
    lex = rt.get("lexer") or {}
    k_map = {k["name"]: k["rate"] for k in (rt.get("kernels") or []) if k.get("rate") is not None}

    bin_map: dict[str, float] = {}
    for app in apps or []:
        if app.get("id") == "omega_lexer":
            continue
        b_kib = (app.get("build") or {}).get("omega_bin_kib")
        if b_kib is not None:
            bin_map[f"app:{app['id']}"] = b_kib
    if lex.get("omega_bin_kib") is not None:
        bin_map["rt:omega_lexer"] = lex["omega_bin_kib"]
    for k in rt.get("kernels") or []:
        if k.get("bin_kib") is not None:
            bin_map[f"rt:{k['name']}"] = k["bin_kib"]
    for w in passing:
        if w.get("bin_kib") is not None:
            bin_map[f"cmp:{w['name']}"] = w["bin_kib"]

    stages_map: dict[str, dict[str, list[Any]]] = {}
    all_stage_keys = PSI_STAGE_KEYS + NATIVE_STAGE_KEYS
    for w in passing:
        wname = w["name"]
        sm = w.get("stage_metrics") or {}
        psi_s = w.get("psi_stages") or {}
        nat_s = w.get("native_stages") or {}
        for sk in all_stage_keys:
            m = sm.get(sk)
            if m is not None:
                ms = m.get("ms")
                rate = m.get("rate")
                in_u = m.get("in_units")
                if ms is not None or rate is not None or in_u is not None:
                    stages_map.setdefault(sk, {})[wname] = [ms, rate, in_u]
            else:
                ms = psi_s.get(sk) if sk.startswith("psi") else nat_s.get(sk)
                if ms is not None and ms > 0:
                    stages_map.setdefault(sk, {})[wname] = [ms, None, None]

    apps_map: dict[str, Any] = {}
    for app in apps or []:
        aid = app.get("id")
        if not aid or aid == "omega_lexer":
            continue
        b = app.get("build") or {}
        aw: dict[str, list[Any]] = {}
        for item in app.get("workloads") or []:
            wn = item.get("name")
            if wn:
                aw[wn] = [
                    item.get("omega_rate"),
                    item.get("rust_rate"),
                    item.get("omega_ms"),
                    item.get("rust_ms"),
                ]
        apps_map[aid] = {
            "build_wall_s": b.get("omega_wall_s"),
            "rust_wall_s": b.get("rust_wall_s"),
            "bin_kib": b.get("omega_bin_kib"),
            "rust_bin_kib": b.get("rust_bin_kib"),
            "rss_mib": b.get("omega_rss_mib"),
            "rust_rss_mib": b.get("rust_rss_mib"),
            "workloads": aw,
        }

    runtime_rates: dict[str, float] = {}
    if lex.get("omega_mibs") is not None:
        runtime_rates["omega_lexer"] = lex["omega_mibs"]
    if lex.get("rust_mibs") is not None:
        runtime_rates["rust_psi00_lexer"] = lex["rust_mibs"]
    for kname, rate in k_map.items():
        runtime_rates[kname] = rate

    entry: dict[str, Any] = {
        "date": date,
        "revision": revision,
        "profile": profile_id,
        "build_wall_s": round(build_wall_s, 1) if build_wall_s is not None else None,
        "floor_ms": w_map.get("floor"),
        "compiler_snapshot_ms": w_map.get("compiler_snapshot"),
        "generics_heavy_ms": w_map.get("generics_heavy"),
        "proof_heavy_ms": w_map.get("proof_heavy"),
        "codegen_heavy_ms": w_map.get("codegen_heavy"),
        "numerical_ms": w_map.get("numerical"),
        "filesystem_ms": w_map.get("filesystem"),
        "lexer_mibs": lex.get("omega_mibs"),
        "rust_lexer_mibs": lex.get("rust_mibs"),
        "call_heavy_ms": k_map.get("call_heavy"),
        "simd_ms": k_map.get("simd"),
        "aggregate_memory_ms": k_map.get("aggregate_memory"),
        "numerical_rt_ms": k_map.get("numerical"),
    }
    if w_map:
        entry["wall_ms"] = w_map
    if rss_map:
        entry["rss_mib"] = rss_map
        entry["peak_rss_mib"] = peak_rss
    if bin_map:
        entry["bin_kib"] = bin_map
    if runtime_rates:
        entry["runtime_rates"] = runtime_rates
    if stages_map:
        entry["stages"] = stages_map
    if apps_map:
        entry["apps"] = apps_map
    return entry


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--data-file", type=Path, required=True, help="Target machine JSON file under wiki/benchmarks/data/")
    ap.add_argument("--profile", default="omega-in-rust", help="Profile id (default: omega-in-rust)")
    ap.add_argument("--profile-name", default="Ω in Rust", help="Profile display name")
    ap.add_argument("--revision", required=True, help="Short git commit SHA")
    ap.add_argument("--date", required=True, help="ISO date YYYY-MM-DD")
    ap.add_argument("--build-wall-s", type=float, required=True, help="Release compiler build wall time in seconds")
    ap.add_argument("--omega-bin", type=Path, help="Optional omega binary to hash for omega_sha256")
    ap.add_argument("--compile-tsv", type=Path, required=True, help="suite/v1 results.tsv")
    ap.add_argument("--runtime-tsv", type=Path, required=True, help="runtime/v1 runtime.tsv")
    ap.add_argument("--app-json", type=Path, action="append", default=[], help="Optional extra app carveout JSON file(s) (merged by id)")
    ap.add_argument("--replace-apps", action="store_true", help="Replace existing profile apps instead of preserving/merging")
    args = ap.parse_args()

    doc = json.loads(args.data_file.read_text())
    compile_data = parse_compile_tsv(args.compile_tsv)
    runtime_data = parse_runtime_tsv(args.runtime_tsv)

    profiles = doc.setdefault("profiles", [])
    idx = next((i for i, p in enumerate(profiles) if p["id"] == args.profile), None)
    existing_apps = [] if (args.replace_apps or idx is None) else list(profiles[idx].get("apps") or [])
    apps_by_id = {a["id"]: a for a in existing_apps if a.get("id")}
    app_order = [a["id"] for a in existing_apps if a.get("id")]
    for app_path in args.app_json:
        app_obj = json.loads(app_path.read_text())
        aid = app_obj.get("id")
        if aid:
            if aid not in apps_by_id:
                app_order.append(aid)
            apps_by_id[aid] = app_obj
    apps: list[dict[str, Any]] = [apps_by_id[aid] for aid in app_order]

    doc["revision"] = args.revision
    doc["date"] = args.date
    if args.omega_bin and args.omega_bin.exists():
        doc["omega_sha256"] = hashlib.sha256(args.omega_bin.read_bytes()).hexdigest()

    prof_obj: dict[str, Any] = {
        "id": args.profile,
        "name": args.profile_name,
        "build_wall_s": round(args.build_wall_s, 1),
        "compile": compile_data,
        "runtime": runtime_data,
        "apps": apps,
    }

    if idx is None:
        profiles.append(prof_obj)
    else:
        profiles[idx] = prof_obj

    hist_entry = build_history_entry(
        args.date,
        args.revision,
        args.profile,
        args.build_wall_s,
        compile_data,
        runtime_data,
        apps,
    )

    history = doc.setdefault("history", [])
    h_idx = next(
        (i for i, h in enumerate(history) if h.get("revision") == args.revision and h.get("profile") == args.profile),
        None,
    )
    if h_idx is None:
        history.append(hist_entry)
    else:
        history[h_idx] = hist_entry

    args.data_file.write_text(json.dumps(doc, indent=2) + "\n")
    print(f"Updated {args.data_file}: {compile_data['passed']}/{compile_data['total']} compile, {runtime_data['passed']}/{runtime_data['total']} runtime, {len(apps)} app carveout(s), {len(history)} history point(s)")


if __name__ == "__main__":
    main()
