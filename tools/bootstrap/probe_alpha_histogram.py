#!/usr/bin/env python3
"""Multi-error histogram probe for `Omega-in-Epsilon` (`bootstrap/omega/`).

Builds an opt-in v3 audit packet for `source/application/alpha_main.omg` (either
directly from the live repository checkout or from an existing v2 deployment
`.bin` via `--from-bin`), runs the compiled `Omega-in-Epsilon` constructor
binary (`omega-constructor` / `omega-constructor-accel`), decodes all reported
`(phase, rc, coord)` refusals in a single pass, maps each coordinate back to
`package/file:line:col`, and prints a deduplicated failure histogram.

Also supports `--self-test` to verify multi-error collection on a synthetic
2-unit program with multiple distinct failures.
"""

from __future__ import annotations

import argparse
import collections
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

USE_RE = re.compile(
    r"^\s*use\s+(?:\{([^}]+)\}/)?([^\s;]+)\s*(?:as\s+[A-Za-z_][A-Za-z0-9_]*\s*)?;",
    re.MULTILINE,
)
PRODUCT_NAME_RE = re.compile(
    r'BuildProduct::(?:Application|Package|Library)\s*\{\s*name:\s*"([^"]+)"'
)
PATH_LOC_RE = re.compile(r'Source::Path\s*\{\s*location:\s*"([^"]+)"\s*\}')
BUNDLED_NAME_RE = re.compile(r'Source::Bundled\s*\{\s*name:\s*"([^"]+)"\s*\}')

PHASE_NAMES = {
    0: "fatal_or_other",
    1: "unit_imports",
    2: "data_names",
    3: "scoped_data",
    4: "layouts",
    5: "declarations",
    6: "unit_bodies",
    7: "machine_bodies",
    8: "mono_machines",
}

RC_NAMES = {
    1: "Reject",
    2: "Incomplete",
    3: "ResourceFailure",
    4: "InternalFailure",
}

# Known indirect edges used by `alpha_main.omg` when building from a v2 `.bin`.
EXTRA_EDGES = (
    ("typed_trees_to_prepared_typed_trees", "omega_source_text"),
    ("canonical_native_pipeline", "backend_isa_alpha"),
    ("checked_program_to_psi", "psi_wire_call_operations"),
)


def norm_path(path: Path) -> Path:
    return Path(os.path.normpath(str(path)))


def parse_manifest_deps(manifest: Path, repo_root: Path) -> tuple[str | None, dict[str, Path]]:
    text = manifest.read_text(encoding="utf-8", errors="replace")
    pkg_dir = manifest.parent
    name_m = PRODUCT_NAME_RE.search(text)
    pkg_name = name_m.group(1) if name_m else pkg_dir.name

    deps: dict[str, Path] = {}
    for m in PATH_LOC_RE.finditer(text):
        dep_dir = norm_path(pkg_dir / m.group(1))
        dep_manifest = dep_dir / "build.omg"
        if not dep_manifest.is_file():
            continue
        dep_text = dep_manifest.read_text(encoding="utf-8", errors="replace")
        dep_name_m = PRODUCT_NAME_RE.search(dep_text)
        if dep_name_m:
            deps[dep_name_m.group(1)] = dep_dir

    for m in BUNDLED_NAME_RE.finditer(text):
        bundled_name = m.group(1)
        bundled_dir = norm_path(repo_root / "source" / "library" / bundled_name)
        if bundled_dir.is_dir():
            deps[bundled_name] = bundled_dir

    return pkg_name, deps


def build_packet_from_repo(repo_root: Path, version: int = 3) -> tuple[bytes, bytes, list[tuple[str, str, int, int]]]:
    """Walk `source/application/alpha_main.omg` and build a v1/v3 packet directly from disk."""
    repo_root = norm_path(repo_root)
    app_dir = norm_path(repo_root / "source" / "application")
    core_dir = norm_path(repo_root / "source" / "library" / "core")
    system_dir = norm_path(repo_root / "source" / "library" / "system")
    hardware_dir = norm_path(repo_root / "source" / "library" / "hardware")

    pkg_name_by_dir: dict[Path, str] = {
        core_dir: "omega_language_core",
        system_dir: "system",
        hardware_dir: "hardware",
    }
    pkg_deps_by_dir: dict[Path, dict[str, Path]] = {}

    def get_pkg_info(pkg_dir: Path) -> tuple[str, dict[str, Path]]:
        if pkg_dir in pkg_deps_by_dir:
            return pkg_name_by_dir[pkg_dir], pkg_deps_by_dir[pkg_dir]
        deps: dict[str, Path] = {
            "omega": core_dir,
            "system": system_dir,
            "hardware": hardware_dir,
        }
        manifest = pkg_dir / "product.omg" if (pkg_dir == app_dir and (pkg_dir / "product.omg").is_file()) else pkg_dir / "build.omg"
        if manifest.is_file():
            pname, parsed = parse_manifest_deps(manifest, repo_root)
            pkg_name_by_dir.setdefault(pkg_dir, pname or pkg_dir.name)
            deps.update(parsed)
        else:
            pkg_name_by_dir.setdefault(pkg_dir, pkg_dir.name)
        pkg_deps_by_dir[pkg_dir] = deps
        return pkg_name_by_dir[pkg_dir], deps

    entry_unit = norm_path(app_dir / "alpha_main.omg")
    if not entry_unit.is_file():
        raise FileNotFoundError(f"Missing entry unit: {entry_unit}")

    visited_units: list[tuple[Path, Path]] = [(app_dir, entry_unit)]
    seen_unit_paths: set[Path] = {entry_unit}
    queue: collections.deque[tuple[Path, Path]] = collections.deque([(app_dir, entry_unit)])
    used_edges: set[tuple[Path, str, Path]] = set()
    unit_bytes_cache: dict[Path, bytes] = {}

    while queue:
        pkg_dir, unit_path = queue.popleft()
        _, deps = get_pkg_info(pkg_dir)
        raw_bytes = unit_path.read_bytes()
        unit_bytes_cache[unit_path] = raw_bytes
        text = raw_bytes.decode("utf-8", errors="replace")
        for m in USE_RE.finditer(text):
            alias, rel_path = m.group(1), m.group(2)
            if alias is None:
                target_pkg = pkg_dir
                candidate = norm_path(pkg_dir / rel_path)
            elif alias == "omega":
                target_pkg = core_dir
                inner = rel_path[len("language/core/") :] if rel_path.startswith("language/core/") else rel_path
                candidate = norm_path(core_dir / inner)
            else:
                target_pkg = deps.get(alias)
                if target_pkg is None:
                    continue
                used_edges.add((pkg_dir, alias, target_pkg))
                candidate = norm_path(target_pkg / rel_path)
            if candidate not in seen_unit_paths and candidate.is_file():
                seen_unit_paths.add(candidate)
                visited_units.append((target_pkg, candidate))
                queue.append((target_pkg, candidate))

    # Order packages: app_dir = 0, core_dir = 1, system_dir = 2 (if used), then sorted rest.
    pkg_dirs_set = {pkg_dir for pkg_dir, _ in visited_units}
    pkg_dirs_set.add(app_dir)
    pkg_dirs_set.add(core_dir)
    ordered_pkgs: list[Path] = [app_dir, core_dir]
    if system_dir in pkg_dirs_set:
        ordered_pkgs.append(system_dir)
    for d in sorted(pkg_dirs_set - set(ordered_pkgs), key=lambda p: p.as_posix()):
        ordered_pkgs.append(d)
    pkg_id_by_dir = {d: i for i, d in enumerate(ordered_pkgs)}

    arena = bytearray()

    def put(blob: bytes) -> tuple[int, int]:
        start = len(arena)
        arena.extend(blob)
        return start, len(arena)

    pkg_rows: list[tuple[int, int, int]] = []
    for d in ordered_pkgs:
        pname, _ = get_pkg_info(d)
        ns, ne = put(pname.encode("utf-8"))
        role = 1 if d == core_dir else (2 if d == system_dir else 0)
        pkg_rows.append((ns, ne, role))

    edge_rows: list[tuple[int, int, int, int]] = []
    emitted_edges: set[tuple[int, str]] = set()
    for src_dir, alias, dst_dir in sorted(used_edges, key=lambda x: (pkg_id_by_dir[x[0]], x[1])):
        req_id = pkg_id_by_dir[src_dir]
        tgt_id = pkg_id_by_dir[dst_dir]
        if (req_id, alias) in emitted_edges:
            continue
        emitted_edges.add((req_id, alias))
        as_, ae = put(alias.encode("utf-8"))
        edge_rows.append((req_id, tgt_id, as_, ae))

    unit_rows: list[tuple[int, int, int, int, int]] = []
    unit_meta: list[tuple[str, str, int, int]] = []
    entry_index = 0
    for pkg_dir, unit_path in visited_units:
        pid = pkg_id_by_dir[pkg_dir]
        pname = pkg_name_by_dir[pkg_dir]
        rel_unit = unit_path.relative_to(pkg_dir).as_posix()
        raw_bytes = unit_bytes_cache[unit_path]
        ss, se = put(raw_bytes)
        ps, pe = put(rel_unit.encode("utf-8"))
        if unit_path == entry_unit:
            entry_index = len(unit_rows)
        unit_rows.append((pid, ss, se, ps, pe))
        unit_meta.append((pname, rel_unit, ss, se))

    en_start, en_end = put(b"entry_start")
    packet = (
        struct.pack(
            "<9I",
            0,
            version,
            len(pkg_rows),
            len(edge_rows),
            len(unit_rows),
            entry_index,
            en_start,
            en_end,
            len(arena),
        )
        + b"".join(struct.pack("<3I", *r) for r in pkg_rows)
        + b"".join(struct.pack("<4I", *r) for r in edge_rows)
        + b"".join(struct.pack("<5I", *r) for r in unit_rows)
        + bytes(arena)
    )
    return packet, bytes(arena), unit_meta


def build_packet_from_v2_bin(bin_path: Path, version: int = 3) -> tuple[bytes, bytes, list[tuple[str, str, int, int]]]:
    """Slice `alpha_main.omg` closure out of a pre-built v2 deployment `.bin` into a v1/v3 packet."""
    data = bin_path.read_bytes()
    magic, ver, pkgs, edges, units, entry_u, es, ee, arena_len, builds = struct.unpack_from("<10I", data, 0)
    if magic != 0 or ver != 2:
        raise ValueError(f"Expected v2 deployment bin (magic=0, ver=2), got magic={magic} ver={ver}")
    off = 40
    pkg_rows = [struct.unpack_from("<3I", data, off + i * 12) for i in range(pkgs)]
    off += pkgs * 12
    edge_rows = [struct.unpack_from("<4I", data, off + i * 16) for i in range(edges)]
    off += edges * 16
    unit_rows = [struct.unpack_from("<5I", data, off + i * 20) for i in range(units)]
    off += units * 20 + pkgs * 8 + builds * 20
    arena = data[off:]

    pkg_names = [arena[s:e].decode("utf-8", "replace") for (s, e, _) in pkg_rows]
    pkg_roles = [r for (_, _, r) in pkg_rows]
    core_pkg = next(i for i, r in enumerate(pkg_roles) if r == 1)
    pkg_by_name = {name: i for i, name in enumerate(pkg_names)}

    existing_edges = {(req, arena[as_:ae].decode("utf-8", "replace")) for (req, _, as_, ae) in edge_rows}
    extra_edges: list[tuple[int, int, bytes]] = []
    for req_name, tgt_name in EXTRA_EDGES:
        if req_name in pkg_by_name and tgt_name in pkg_by_name:
            r_id, t_id = pkg_by_name[req_name], pkg_by_name[tgt_name]
            if (r_id, tgt_name) not in existing_edges:
                extra_edges.append((r_id, t_id, tgt_name.encode("utf-8")))

    edge_map = {(req, arena[as_:ae].decode("utf-8", "replace")): tgt for (req, tgt, as_, ae) in edge_rows}
    for r_id, t_id, al_b in extra_edges:
        edge_map[(r_id, al_b.decode("utf-8"))] = t_id

    unit_map = {(p, arena[ps:pe].decode("utf-8", "replace")): idx for idx, (p, _, _, ps, pe) in enumerate(unit_rows)}
    alpha_u = next(i for i, (p, _, _, ps, pe) in enumerate(unit_rows) if p == 0 and arena[ps:pe] == b"alpha_main.omg")

    visited: set[int] = {alpha_u}
    queue: collections.deque[int] = collections.deque([alpha_u])
    while queue:
        u = queue.popleft()
        p, s, e, _, _ = unit_rows[u]
        src = arena[s:e].decode("utf-8", "replace")
        for m in USE_RE.finditer(src):
            al, path = m.group(1), m.group(2)
            if al is None:
                tp = p
            elif al == "omega":
                tp = core_pkg
                if path.startswith("language/core/"):
                    path = path[len("language/core/") :]
            else:
                tp = edge_map.get((p, al))
            if tp is not None and (tp, path) in unit_map and unit_map[(tp, path)] not in visited:
                visited.add(unit_map[(tp, path)])
                queue.append(unit_map[(tp, path)])

    vp = {unit_rows[u][0] for u in visited}
    vp.add(core_pkg)

    na = bytearray()

    def put(b: bytes) -> tuple[int, int]:
        s = len(na)
        na.extend(b)
        return s, len(na)

    o2n: dict[int, int] = {}
    np_rows: list[tuple[int, int, int]] = []
    for pi, (ns, ne, r) in enumerate(pkg_rows):
        if pi not in vp:
            continue
        o2n[pi] = len(np_rows)
        s, e = put(arena[ns:ne])
        np_rows.append((s, e, 0 if r == 3 else r))

    ne_rows: list[tuple[int, int, int, int]] = []
    for req, tgt, as_, ae in edge_rows:
        if req in o2n and tgt in o2n:
            s, e = put(arena[as_:ae])
            ne_rows.append((o2n[req], o2n[tgt], s, e))
    for r_id, t_id, al_b in extra_edges:
        if r_id in o2n and t_id in o2n:
            s, e = put(al_b)
            ne_rows.append((o2n[r_id], o2n[t_id], s, e))

    nu_rows: list[tuple[int, int, int, int, int]] = []
    eu = 0
    unit_meta: list[tuple[str, str, int, int]] = []
    for idx, (p, s, e, ps, pe) in enumerate(unit_rows):
        if idx not in visited:
            continue
        ss, se = put(arena[s:e])
        nps, npe = put(arena[ps:pe])
        if idx == alpha_u:
            eu = len(nu_rows)
        nu_rows.append((o2n[p], ss, se, nps, npe))
        unit_meta.append((pkg_names[p], arena[ps:pe].decode("utf-8", "replace"), ss, se))

    en = put(b"entry_start")
    pkt = (
        struct.pack("<9I", 0, version, len(np_rows), len(ne_rows), len(nu_rows), eu, en[0], en[1], len(na))
        + b"".join(struct.pack("<3I", *r) for r in np_rows)
        + b"".join(struct.pack("<4I", *r) for r in ne_rows)
        + b"".join(struct.pack("<5I", *r) for r in nu_rows)
        + bytes(na)
    )
    return pkt, bytes(na), unit_meta


def decode_accel_output(raw: bytes) -> tuple[int, bytes]:
    """Decode `omega-constructor-accel` tagged output (`[tag:u8, rc:i32, payload...]`) or raw stdout."""
    if len(raw) >= 5 and raw[0] in (0, 1, 2):
        rc = struct.unpack_from("<i", raw, 1)[0]
        return rc, raw[5:]
    return -1, raw


def classify_line(line: str) -> str:
    s = line.strip()
    if not s:
        return "<empty>"
    if s.startswith("use "):
        return "use-import"
    if re.match(r"^(?:public\s+)?asm\b", s):
        return "asm-machine"
    if re.match(r"^(?:public\s+)?data\b", s):
        return "data-decl"
    if re.match(r"^(?:public\s+)?(?:boundary\s+)?trait\b", s):
        return "trait-decl"
    if re.match(r"^(?:public\s+)?machine\b", s):
        return "machine-decl"
    if re.match(r"^(?:public\s+)?const\b", s):
        return "const-decl"
    if re.match(r"^(?:public\s+)?type\b", s):
        return "type-alias"
    if re.match(r"^(?:public\s+)?implementation\b", s):
        return "implementation"
    if s.startswith("transition ") or s.startswith("transition{") or s.startswith("transition {"):
        return "transition"
    if s.startswith("match "):
        return "match"
    if s.startswith("let "):
        return "let-binding"
    if s.startswith("return ") or s == "return;":
        return "return"
    if "::" in s and "(" in s:
        return "qualified-call"
    if "(" in s:
        return "call-or-expr"
    return s.split()[0][:24]


def resolve_coord(coord: int, arena: bytes, unit_meta: list[tuple[str, str, int, int]]) -> dict[str, object]:
    for ui, (pkg, unit_path, ss, se) in enumerate(unit_meta):
        if ss <= coord < se:
            src = arena[ss:se].decode("utf-8", "replace")
            rel = coord - ss
            line_no = src[:rel].count("\n") + 1
            last_nl = src[:rel].rfind("\n")
            col_no = rel - last_nl
            lines = src.splitlines()
            snippet = lines[line_no - 1].strip() if 1 <= line_no <= len(lines) else ""
            return {
                "unit": ui,
                "package": pkg,
                "file": unit_path,
                "line": line_no,
                "col": col_no,
                "snippet": snippet,
                "bucket": classify_line(snippet),
            }
    return {
        "unit": -1,
        "package": "<global>",
        "file": "<none>",
        "line": 0,
        "col": 0,
        "snippet": "",
        "bucket": "<global>",
    }


def run_audit(
    constructor: Path,
    packet: bytes,
    arena: bytes,
    unit_meta: list[tuple[str, str, int, int]],
    nice_level: int | None = 15,
    poll_seconds: float = 30.0,
) -> dict[str, object]:
    cmd: list[str] = []
    if nice_level is not None and os.name == "posix":
        cmd.extend(["nice", "-n", str(nice_level)])
    cmd.append(str(constructor))

    t0 = time.time()
    with tempfile.NamedTemporaryFile(prefix="omega_audit_", suffix=".pkt", delete=False) as tf_in, tempfile.NamedTemporaryFile(
        prefix="omega_audit_", suffix=".out", delete=False
    ) as tf_out:
        in_path = Path(tf_in.name)
        out_path = Path(tf_out.name)
        tf_in.write(packet)

    peak_rss_kb = 0
    try:
        with in_path.open("rb") as fin, out_path.open("wb") as fout:
            proc = subprocess.Popen(cmd, stdin=fin, stdout=fout, stderr=subprocess.PIPE)
            next_log = t0 + poll_seconds
            while proc.poll() is None:
                if os.name == "posix":
                    try:
                        status_text = Path(f"/proc/{proc.pid}/status").read_text(encoding="utf-8")
                        for ln in status_text.splitlines():
                            if ln.startswith("VmRSS:"):
                                kb = int(ln.split()[1])
                                if kb > peak_rss_kb:
                                    peak_rss_kb = kb
                                if time.time() >= next_log:
                                    print(
                                        f"  [t={time.time() - t0:6.1f}s] VmRSS={kb / 1024:7.1f}MiB peak={peak_rss_kb / 1024:7.1f}MiB",
                                        file=sys.stderr,
                                        flush=True,
                                    )
                                    next_log = time.time() + poll_seconds
                                break
                    except OSError:
                        pass
                time.sleep(0.25)
            stderr_bytes = proc.stderr.read() if proc.stderr else b""
        raw = out_path.read_bytes()
    finally:
        in_path.unlink(missing_ok=True)
        out_path.unlink(missing_ok=True)

    wall = time.time() - t0
    accel_rc, payload = decode_accel_output(raw)
    exit_code = accel_rc if accel_rc >= 0 else proc.returncode

    if len(payload) < 8:
        raise RuntimeError(
            f"Audit payload too short ({len(payload)} bytes; raw={len(raw)} bytes, exit={exit_code}, stderr={stderr_bytes.decode('utf-8', 'replace')!r})"
        )

    count, overflow = struct.unpack_from("<2I", payload, 0)
    entries: list[dict[str, object]] = []
    for i in range(count):
        off = 8 + i * 12
        if off + 12 > len(payload):
            break
        phase, rc, coord = struct.unpack_from("<3I", payload, off)
        loc = resolve_coord(coord, arena, unit_meta)
        entries.append(
            {
                "phase_id": phase,
                "phase": PHASE_NAMES.get(phase, f"phase_{phase}"),
                "rc_id": rc,
                "rc": RC_NAMES.get(rc, f"rc_{rc}"),
                "coord": coord,
                **loc,
            }
        )

    by_phase = collections.Counter(e["phase"] for e in entries)
    by_bucket = collections.Counter(f"{e['phase']}:{e['rc']}:{e['bucket']}" for e in entries)
    by_file = collections.Counter(f"{e['package']}/{e['file']}" for e in entries)

    return {
        "exit_code": exit_code,
        "wall_seconds": round(wall, 2),
        "peak_rss_mib": round(peak_rss_kb / 1024.0, 1),
        "unit_count": len(unit_meta),
        "arena_mib": round(len(arena) / (1024 * 1024), 2),
        "failure_count": count,
        "overflow_count": overflow,
        "by_phase": dict(by_phase.most_common()),
        "by_bucket": dict(by_bucket.most_common()),
        "by_file": dict(by_file.most_common(25)),
        "entries": entries,
    }


def run_self_test(constructor: Path) -> int:
    """Verify v3 audit mode collects multiple independent failures in a single run."""
    arena = bytearray()

    def put(b: bytes) -> tuple[int, int]:
        s = len(arena)
        arena.extend(b)
        return s, len(arena)

    # Synthetic 2-unit program with 3 distinct failures across separate machines:
    # 1) `bad_one`: unsupported `asm` / missing body / unsupported construct
    # 2) `bad_two`: calls unknown symbol
    # 3) `bad_three`: returns wrong type / unproved construct
    main_src = (
        b"use helper.omg as helper;\n"
        b"machine entry_start() -> u8 {\n"
        b"    let a: u8 = |helper|::bad_one();\n"
        b"    let b: u8 = |helper|::bad_two();\n"
        b"    let c: u8 = |helper|::bad_three();\n"
        b"    a +% b +% c\n"
        b"}\n"
    )
    helper_src = (
        b"public machine bad_one() -> u8 {\n"
        b"    missing_symbol_one()\n"
        b"}\n"
        b"public machine bad_two() -> u8 {\n"
        b"    missing_symbol_two()\n"
        b"}\n"
        b"public machine bad_three() -> u8 {\n"
        b"    missing_symbol_three()\n"
        b"}\n"
    )
    p0 = put(b"test_app")
    p1 = put(b"omega_language_core")
    u0_src = put(main_src)
    u0_path = put(b"main.omg")
    u1_src = put(helper_src)
    u1_path = put(b"helper.omg")
    en = put(b"entry_start")

    pkt = (
        struct.pack("<9I", 0, 3, 2, 0, 2, 0, en[0], en[1], len(arena))
        + struct.pack("<3I", p0[0], p0[1], 0)
        + struct.pack("<3I", p1[0], p1[1], 1)
        + struct.pack("<5I", 0, u0_src[0], u0_src[1], u0_path[0], u0_path[1])
        + struct.pack("<5I", 0, u1_src[0], u1_src[1], u1_path[0], u1_path[1])
        + bytes(arena)
    )
    meta = [
        ("test_app", "main.omg", u0_src[0], u0_src[1]),
        ("test_app", "helper.omg", u1_src[0], u1_src[1]),
    ]
    report = run_audit(constructor, pkt, bytes(arena), meta, nice_level=None, poll_seconds=5.0)
    if report["failure_count"] != 3:
        print(f"SELF-TEST FAIL: expected 3 failures, got {report['failure_count']}", file=sys.stderr)
        print(json.dumps(report, indent=2), file=sys.stderr)
        return 1
    lines = sorted(e["line"] for e in report["entries"])
    if lines != [2, 5, 8]:
        print(f"SELF-TEST FAIL: expected failure lines [2, 5, 8], got {lines}", file=sys.stderr)
        print(json.dumps(report, indent=2), file=sys.stderr)
        return 1
    print(f"probe_alpha_histogram self-test: PASS (collected all 3 failures at lines {lines} in {report['wall_seconds']}s)")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--constructor", type=Path, required=True, help="Path to omega-constructor / omega-constructor-accel binary.")
    parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[2], help="Repository root.")
    parser.add_argument("--from-bin", type=Path, default=None, help="Optional pre-built v2 deployment .bin instead of walking repo checkout.")
    parser.add_argument("--self-test", action="store_true", help="Run synthetic multi-error self-test against --constructor.")
    parser.add_argument("--json", action="store_true", help="Emit full JSON report.")
    parser.add_argument("--max-entries", type=int, default=40, help="Max itemized failures to print in text mode.")
    args = parser.parse_args()

    if args.self_test:
        return run_self_test(args.constructor)

    if args.from_bin is not None:
        pkt, arena, meta = build_packet_from_v2_bin(args.from_bin, version=3)
    else:
        pkt, arena, meta = build_packet_from_repo(args.repo_root.resolve(), version=3)

    print(
        f"[audit] built v3 packet: units={len(meta)} arena={len(arena) / (1024 * 1024):.2f}MiB",
        file=sys.stderr,
        flush=True,
    )
    report = run_audit(args.constructor, pkt, arena, meta)

    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(
            f"Omega-in-Epsilon v3 audit: {report['failure_count']} unique failure(s) "
            f"(overflow={report['overflow_count']}) across {report['unit_count']} units "
            f"({report['arena_mib']} MiB) in {report['wall_seconds']}s (peak RSS {report['peak_rss_mib']} MiB)"
        )
        print("\nBy phase:")
        for k, v in report["by_phase"].items():
            print(f"  {v:4d}  {k}")
        print("\nBy bucket:")
        for k, v in list(report["by_bucket"].items())[:25]:
            print(f"  {v:4d}  {k}")
        print("\nTop failing files:")
        for k, v in list(report["by_file"].items())[:15]:
            print(f"  {v:4d}  {k}")
        if report["entries"]:
            print(f"\nFirst {min(len(report['entries']), args.max_entries)} failure(s):")
            for e in report["entries"][: args.max_entries]:
                print(
                    f"  [{e['phase']}:{e['rc']}] {e['package']}/{e['file']}:{e['line']}:{e['col']}  {e['snippet']}"
                )
    return 0 if report["failure_count"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
