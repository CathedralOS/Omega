#!/usr/bin/env python3
"""Fast static subset gate for the `alpha_main.omg` bootstrap closure.

Walks the exact transitive `use` closure of `source/application/alpha_main.omg`
across `source/application/product.omg`, referenced package `build.omg` files,
and `source/library/{core,system,hardware}`, then checks that the closure stays
within the audited `Omega-in-Epsilon` (`bootstrap/omega/SUBSET.md`) boundary:

  1. No new `asm` / `asm machine` declarations outside the audited sealed-leaf
     allowlist (`tools/ratchets/alpha_subset_asm.txt`).
  2. No hosted-only concurrency, thread, network, or subprocess imports in
     `alpha_main.omg`'s closure (keeps `alpha_bootstrap` single-threaded).
  3. No overloaded free `machine` names within the same unit.
  4. No `where` clauses on declarations in the closure.

Runs in <1s with zero compiler invocation.
"""

from __future__ import annotations

import argparse
import collections
import json
import os
import re
import sys
import tempfile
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
DEP_ALIAS_RE = re.compile(r'alias:\s*"([^"]+)"')
ASM_DECL_RE = re.compile(r"^\s*(?:public\s+)?asm(?:\s*\[[^\]]*\])?\s+machine\b")
FREE_MACHINE_RE = re.compile(
    r"^(?:public\s+)?(?:asm(?:\s*\[[^\]]*\])?\s+)?machine\s+([A-Za-z_][A-Za-z0-9_]*)\s*(?:<[^>]*>)?\s*\("
)
WHERE_CLAUSE_RE = re.compile(r"^\s*where\b")

HOSTED_ONLY_IMPORTS = (
    "{system}/thread/",
    "{system}/wait_wake/",
    "{system}/network/",
    "{system}/audio/",
    "{system}/window/",
    "{system}/input/",
    "{system}/loader/",
    "{system}/console_process/",
    "{system}/process_list/",
    "{omega}/language/core/concurrency/",
    "{omega}/language/core/process/program_launch",
    "{worker_host}/",
    "{bounded_process}/",
)


def strip_comments_and_strings(line: str, in_block_comment: bool = False) -> tuple[str, bool]:
    """Remove string literals and line/block comments for lightweight syntax checks."""
    out: list[str] = []
    index = 0
    length = len(line)
    in_string = False
    while index < length:
        ch = line[index]
        if in_block_comment:
            if ch == "*" and index + 1 < length and line[index + 1] == "/":
                in_block_comment = False
                index += 2
                continue
            index += 1
            continue
        if in_string:
            if ch == "\\" and index + 1 < length:
                index += 2
                continue
            if ch == '"':
                in_string = False
                out.append('"')
            index += 1
            continue
        if ch == "/" and index + 1 < length and line[index + 1] == "/":
            break
        if ch == "/" and index + 1 < length and line[index + 1] == "*":
            in_block_comment = True
            index += 2
            continue
        if ch == '"':
            in_string = True
            out.append('"')
            index += 1
            continue
        out.append(ch)
        index += 1
    return "".join(out), in_block_comment


def parse_package_manifest(build_file: Path, repo_root: Path) -> tuple[str | None, dict[str, Path]]:
    """Extract package name and alias -> directory map from a build/product .omg file."""
    text = build_file.read_text(encoding="utf-8", errors="replace")
    pkg_dir = build_file.parent
    name_match = PRODUCT_NAME_RE.search(text)
    pkg_name = name_match.group(1) if name_match else None

    deps: dict[str, Path] = {}
    for match in PATH_LOC_RE.finditer(text):
        rel_loc = match.group(1)
        dep_dir = (pkg_dir / rel_loc).resolve()
        dep_build = dep_dir / "build.omg"
        if not dep_build.is_file():
            continue
        dep_text = dep_build.read_text(encoding="utf-8", errors="replace")
        dep_name_match = PRODUCT_NAME_RE.search(dep_text)
        if dep_name_match:
            deps[dep_name_match.group(1)] = dep_dir

    for match in BUNDLED_NAME_RE.finditer(text):
        bundled_name = match.group(1)
        bundled_dir = (repo_root / "source" / "library" / bundled_name).resolve()
        if bundled_dir.is_dir():
            deps[bundled_name] = bundled_dir

    return pkg_name, deps


def discover_alpha_closure(repo_root: Path) -> list[Path]:
    """Return sorted repo-relative paths of all .omg units reachable from alpha_main.omg."""
    app_dir = (repo_root / "source" / "application").resolve()
    core_dir = (repo_root / "source" / "library" / "core").resolve()
    system_dir = (repo_root / "source" / "library" / "system").resolve()
    hardware_dir = (repo_root / "source" / "library" / "hardware").resolve()

    # Cache package_dir -> alias_map lazily as packages are visited.
    pkg_deps_cache: dict[Path, dict[str, Path]] = {}

    def get_deps(pkg_dir: Path) -> dict[str, Path]:
        if pkg_dir in pkg_deps_cache:
            return pkg_deps_cache[pkg_dir]
        deps: dict[str, Path] = {
            "omega": core_dir,
            "system": system_dir,
            "hardware": hardware_dir,
        }
        manifest = pkg_dir / "product.omg" if (pkg_dir == app_dir and (pkg_dir / "product.omg").is_file()) else pkg_dir / "build.omg"
        if manifest.is_file():
            _, parsed = parse_package_manifest(manifest, repo_root)
            deps.update(parsed)
        pkg_deps_cache[pkg_dir] = deps
        return deps

    entry_unit = (app_dir / "alpha_main.omg").resolve()
    if not entry_unit.is_file():
        raise FileNotFoundError(f"Missing entry unit: {entry_unit}")

    visited: set[Path] = {entry_unit}
    queue: collections.deque[tuple[Path, Path]] = collections.deque([(app_dir, entry_unit)])

    while queue:
        pkg_dir, unit_path = queue.popleft()
        deps = get_deps(pkg_dir)
        text = unit_path.read_text(encoding="utf-8", errors="replace")
        for match in USE_RE.finditer(text):
            alias, rel_path = match.group(1), match.group(2)
            if alias is None:
                target_pkg = pkg_dir
                candidate = (pkg_dir / rel_path).resolve()
            elif alias == "omega":
                target_pkg = core_dir
                inner = rel_path[len("language/core/") :] if rel_path.startswith("language/core/") else rel_path
                candidate = (core_dir / inner).resolve()
            else:
                target_pkg = deps.get(alias)
                if target_pkg is None:
                    continue
                candidate = (target_pkg / rel_path).resolve()
            if candidate.is_file() and candidate not in visited:
                visited.add(candidate)
                queue.append((target_pkg, candidate))

    return sorted(path.relative_to(repo_root) for path in visited)


def load_ratchet_allowlist(path: Path) -> set[str]:
    if not path.is_file():
        return set()
    entries: set[str] = set()
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        entries.add(line)
    return entries


def audit_closure(repo_root: Path, closure: list[Path], asm_allowlist: set[str]) -> dict[str, object]:
    asm_files: list[str] = []
    new_asm_violations: list[dict[str, object]] = []
    hosted_import_violations: list[dict[str, object]] = []
    overload_violations: list[dict[str, object]] = []
    where_violations: list[dict[str, object]] = []
    total_bytes = 0

    for rel_path in closure:
        rel_posix = rel_path.as_posix()
        full_path = repo_root / rel_path
        text = full_path.read_text(encoding="utf-8", errors="replace")
        total_bytes += len(text.encode("utf-8"))

        file_has_asm = False
        free_machines: dict[str, int] = {}
        brace_depth = 0
        in_block_comment = False
        check_overloads = rel_posix.startswith("source/application/") or rel_posix.startswith(
            "source/subsystems/compiler/"
        )
        for line_no, raw_line in enumerate(text.splitlines(), start=1):
            stripped, in_block_comment = strip_comments_and_strings(raw_line, in_block_comment)
            if brace_depth == 0:
                if ASM_DECL_RE.match(stripped):
                    file_has_asm = True
                    if rel_posix not in asm_allowlist:
                        new_asm_violations.append(
                            {"file": rel_posix, "line": line_no, "text": raw_line.strip()}
                        )
                if check_overloads:
                    machine_match = FREE_MACHINE_RE.match(stripped)
                    if machine_match:
                        mname = machine_match.group(1)
                        if mname in free_machines:
                            overload_violations.append(
                                {
                                    "file": rel_posix,
                                    "line": line_no,
                                    "machine": mname,
                                    "first_line": free_machines[mname],
                                }
                            )
                        else:
                            free_machines[mname] = line_no
                if WHERE_CLAUSE_RE.match(stripped):
                    where_violations.append(
                        {"file": rel_posix, "line": line_no, "text": raw_line.strip()}
                    )
                if stripped.lstrip().startswith("use "):
                    for banned in HOSTED_ONLY_IMPORTS:
                        if banned in stripped:
                            hosted_import_violations.append(
                                {
                                    "file": rel_posix,
                                    "line": line_no,
                                    "import": banned,
                                    "text": raw_line.strip(),
                                }
                            )
            brace_depth += stripped.count("{") - stripped.count("}")
            if brace_depth < 0:
                brace_depth = 0

        if file_has_asm:
            asm_files.append(rel_posix)

    stale_allowlist = sorted(asm_allowlist - set(asm_files))
    return {
        "unit_count": len(closure),
        "total_bytes": total_bytes,
        "asm_files": sorted(asm_files),
        "new_asm_violations": new_asm_violations,
        "stale_asm_allowlist": stale_allowlist,
        "hosted_import_violations": hosted_import_violations,
        "overload_violations": overload_violations,
        "where_violations": where_violations,
    }


def run_self_test() -> int:
    """Verify positive and negative twins for all four subset gate rules."""
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        app = root / "source" / "application"
        comp = root / "source" / "subsystems" / "compiler" / "sample"
        lib = root / "source" / "library"
        for d in (app, comp, lib / "core", lib / "system", lib / "hardware"):
            d.mkdir(parents=True, exist_ok=True)
        (app / "product.omg").write_text(
            'BuildProduct::Application { name: "app" }\n'
            'Source::Path { location: "../subsystems/compiler/sample" }\n',
            encoding="utf-8",
        )
        (comp / "build.omg").write_text('BuildProduct::Package { name: "sample" }\n', encoding="utf-8")

        # Positive case: clean code + `where` inside block comment passes.
        (app / "alpha_main.omg").write_text(
            "use {sample}/mod.omg;\n"
            "/* prose\nwhere this is only a comment\n*/\n"
            "machine main() -> u8 { return 0; }\n",
            encoding="utf-8",
        )
        (comp / "mod.omg").write_text("public machine helper() -> u8 { return 1; }\n", encoding="utf-8")
        closure = discover_alpha_closure(root)
        ok_report = audit_closure(root, closure, set())
        assert ok_report["unit_count"] == 2, ok_report
        assert not (
            ok_report["new_asm_violations"]
            or ok_report["hosted_import_violations"]
            or ok_report["overload_violations"]
            or ok_report["where_violations"]
        ), ok_report

        # Negative case: triggers all 4 violations in compiler code.
        (comp / "mod.omg").write_text(
            "use {system}/thread/thread.omg;\n"
            "public asm machine bad_asm() -> u8 { return 0; }\n"
            "public machine dup() -> u8\n"
            "where T: Copy\n"
            "{ return 0; }\n"
            "public machine dup(x: u8) -> u8 { return x; }\n",
            encoding="utf-8",
        )
        bad_report = audit_closure(root, closure, set())
        assert len(bad_report["new_asm_violations"]) == 1, bad_report
        assert len(bad_report["hosted_import_violations"]) == 1, bad_report
        assert len(bad_report["overload_violations"]) == 1, bad_report
        assert len(bad_report["where_violations"]) == 1, bad_report

    print("check_alpha_subset self-test: PASS (positive + 4 negative twins)")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
        help="Repository root directory.",
    )
    parser.add_argument(
        "--allowlist",
        type=Path,
        default=None,
        help="Path to alpha_subset_asm.txt ratchet allowlist.",
    )
    parser.add_argument("--list-closure", action="store_true", help="Print all units in the closure.")
    parser.add_argument("--print-asm-allowlist", action="store_true", help="Print current asm files in the closure.")
    parser.add_argument("--json", action="store_true", help="Emit JSON summary.")
    parser.add_argument("--self-test", action="store_true", help="Run built-in positive/negative self-tests.")
    args = parser.parse_args()

    if args.self_test:
        return run_self_test()

    repo_root = args.repo_root.resolve()
    allowlist_path = args.allowlist or (repo_root / "tools" / "ratchets" / "alpha_subset_asm.txt")
    closure = discover_alpha_closure(repo_root)

    if args.list_closure:
        for rel in closure:
            print(rel.as_posix())
        return 0

    allowlist = load_ratchet_allowlist(allowlist_path)
    report = audit_closure(repo_root, closure, allowlist)

    if args.print_asm_allowlist:
        for item in report["asm_files"]:
            print(item)
        return 0

    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(
            f"alpha_main.omg closure: {report['unit_count']} units, "
            f"{report['total_bytes'] / (1024 * 1024):.2f} MiB, "
            f"{len(report['asm_files'])} allowlisted asm file(s)"
        )
        for v in report["new_asm_violations"]:
            print(
                f"ERROR [new-asm] {v['file']}:{v['line']}: new `asm machine` in alpha_main.omg closure: {v['text']}",
                file=sys.stderr,
            )
        for v in report["hosted_import_violations"]:
            print(
                f"ERROR [hosted-import] {v['file']}:{v['line']}: hosted-only import `{v['import']}` in alpha_main.omg closure: {v['text']}",
                file=sys.stderr,
            )
        for v in report["overload_violations"]:
            print(
                f"ERROR [overload] {v['file']}:{v['line']}: overloaded free machine `{v['machine']}` (first declared at line {v['first_line']})",
                file=sys.stderr,
            )
        for v in report["where_violations"]:
            print(
                f"ERROR [where-clause] {v['file']}:{v['line']}: `where` clause in alpha_main.omg closure: {v['text']}",
                file=sys.stderr,
            )

    failed = bool(
        report["new_asm_violations"]
        or report["hosted_import_violations"]
        or report["overload_violations"]
        or report["where_violations"]
    )
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
