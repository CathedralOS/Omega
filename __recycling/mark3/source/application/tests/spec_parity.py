"""Compare Rust and Omega-written CLIs across the ``samples/spec/`` corpus.

Runs both ``source-rust`` (reference) and ``source/`` (Omega-written) CLIs from
the repository root with repo-relative paths and isolated temporary build/run
directories so the Git tree remains clean and ``source/``'s depth-6 library
root search resolves ``source/library/`` at depth 0.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePath, PureWindowsPath
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time


REPO = Path(__file__).resolve().parents[3]
SPEC_ROOT = REPO / "samples" / "spec"
LIBRARY_ROOT = REPO / "source" / "library"

REJECTION_FILES = (
    "expected_diagnostic.txt",
    "expected_error.txt",
    "expected.txt",
)
NATIVE_REJECTION_FILE = "expected_native_error.txt"

UNJUDGED_PREFIXES = (
    "not supported yet",
    "no product route yet",
    "compiler defect:",
    "internal compiler error:",
)
UNJUDGED_SUBSTRINGS = (
    "the checker does not support this construct yet",
)

CANONICAL_STAGES = (
    "cli",
    "loader",
    "lex",
    "parse",
    "index",
    "mono",
    "lower",
    "check",
    "psi_opt",
    "psi_run",
    "emit",
    "native_run",
    "oracle",
    "parity",
)
STAGE_ORDER = {name: idx for idx, name in enumerate(CANONICAL_STAGES)}

# Curated path-substring filters aligning samples/spec/ coverage with Tracks A-D.
TRACK_FILTERS = {
    "A": [
        "samples/spec/layouts/",
        "native_borrow",
        "device_access_mmio",
        "device_extent_access",
        "placed_stable_write",
        "placed_entry_ram",
        "installed_entry_storage",
        "opaque_closed_carrier_exchange",
        "linear_owner_borrowed_projection",
    ],
    "B": [
        "dynamic_trait_dispatch",
        "existential",
        "some_",
        "transparent_generic_aliases",
        "generic_calling_policy",
        "generic_",
        "boundary_provider_call",
        "external_leaf_binding",
        "external_root_bound",
        "progress_provider",
        "provider_contract_endpoint",
        "selected_provider_issuance",
        "checked_provider",
        "unannotated_direct_boundary_call",
        "suspension",
        "blocking",
    ],
    "C": [
        "task_runtime_start",
        "task_activation_surface",
        "atomic_bitwise_rmw",
        "atomic_boolean_store",
        "atomic_bounded_fetch",
        "atomic_cell",
        "atomic_compare_exchange_once",
        "atomic_operand_carrier_once",
        "atomic_param_swap_and_bool",
        "atomic_try_exchange_once",
        "case_payload_atomic",
        "atomic_bounded_resident",
        "double_indexed_rmw",
    ],
    "D": [
        "enable_unsafe",
        "exclude_service",
        "native_borrow_parent_unsafe",
        "native_borrow_unsafe_reach",
        "external_root_bound",
        "selected_native_code_layout",
        "build_const_storage",
    ],
}

SOURCE_ERROR_DETAILS = re.compile(
    r"\(err=(?P<code>\d+),\s*stage=(?P<stage>[^,]+),\s*pos=(?P<pos>\d+)\):\s*(?P<msg>.*)$"
)
SOURCE_COMPILER_ERR_RE = re.compile(
    r"^error:\s+(?P<cmd>\S+)\s+(?P<path>.+?)\s+" + SOURCE_ERROR_DETAILS.pattern
)
SOURCE_SIMPLE_ERR_RE = re.compile(
    r"^error:\s+(?P<cmd>\S+)\s+(?P<path>(?:[A-Za-z]:)?[^:\r\n]+?\.omg|\S+):\s*(?P<msg>.*)$"
)
RUST_ERROR_LOCATION_RE = re.compile(
    r"^error: (?:.*?\.omg|/.*?|[A-Za-z]:[\\/].*?):[0-9]+:[0-9]+: "
)
RUST_LOCATION_LINE_RE = re.compile(r"^(?:at |in package `[^`]*`, )(?P<position>.+:[0-9]+:[0-9]+)$")
RUST_PSI_EXIT_RE = re.compile(r"^Psi exit (-?\d+)$")

# Mirror tools/xtask/src/samples.rs CLI_FLAG_SPECS: (arity, allow_check, allow_build, allow_run).
CLI_FLAG_SPECS: dict[str, tuple[int, bool, bool, bool]] = {
    "--floor-only": (0, True, False, False),
    "--verify": (0, True, False, False),
    "--allow": (1, True, True, False),
    "--program": (2, True, True, False),
    "--program-read": (1, True, True, False),
    "--program-write": (1, True, True, False),
    "--program-timeout": (1, True, True, False),
    "--network-peer": (1, True, True, False),
    "--network-max-datagram": (1, True, True, False),
    "--compare-tests": (0, False, True, False),
    "--bootstrap-assumptions": (1, False, True, False),
    "--interrupt-delivery-assumptions": (1, False, True, False),
    "--offline": (0, True, True, False),
    "--timings": (0, True, True, False),
    "--timings-tsv": (0, True, True, False),
    "--validator": (1, True, True, False),
    "--every-validator": (0, True, True, False),
    "--disable-optimization": (1, True, True, False),
    "--build-directories-readonly": (1, True, True, True),
    "--build-directories-readwrite": (1, True, True, True),
    "--run-allow": (1, False, False, True),
    "--run-program": (2, False, False, True),
    "--run-program-read": (1, False, False, True),
    "--run-program-write": (1, False, False, True),
    "--run-program-timeout": (1, False, False, True),
    "--run-directories-readonly": (1, False, False, True),
    "--run-directories-readwrite": (1, False, False, True),
    "--keep": (0, False, False, True),
    "--verbose": (0, True, True, True),
}


def filter_cli_args(cli_args: list[str], cmd_kind: str) -> list[str]:
    kind_idx = {"check": 1, "build": 2, "run": 3}[cmd_kind]
    out: list[str] = []
    i = 0
    while i < len(cli_args):
        tok = cli_args[i]
        spec = CLI_FLAG_SPECS.get(tok)
        if spec is None:
            if cmd_kind in ("check", "build"):
                out.append(tok)
            i += 1
            continue
        arity = spec[0]
        end = min(i + 1 + arity, len(cli_args))
        if spec[kind_idx]:
            out.extend(cli_args[i:end])
        i = end
    return out

WINDOWS_TRAP_CODES = {
    0xC0000005,  # STATUS_ACCESS_VIOLATION
    0xC000001D,  # STATUS_ILLEGAL_INSTRUCTION
    0xC0000094,  # STATUS_INTEGER_DIVIDE_BY_ZERO
    0xC0000096,  # STATUS_PRIVILEGED_INSTRUCTION
    0xC00000FD,  # STATUS_STACK_OVERFLOW
    0x80000003,  # STATUS_BREAKPOINT
    0x80000004,  # STATUS_SINGLE_STEP
}


def detect_host_target() -> str:
    sys_name = platform.system().lower()
    mach = platform.machine().lower()
    if mach in ("amd64", "x86_64", "x64"):
        arch = "x86_64"
    elif mach in ("arm64", "aarch64"):
        arch = "arm64"
    else:
        arch = mach
    if sys_name == "windows":
        return f"windows_{arch}"
    if sys_name == "darwin":
        return f"macos_{arch}"
    if sys_name == "linux":
        return f"linux_{arch}"
    return f"{sys_name}_{arch}"


def strip_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        if i + 1 < n and text[i] == "/" and text[i + 1] == "/":
            while i < n and text[i] != "\n":
                i += 1
        elif i + 1 < n and text[i] == "/" and text[i + 1] == "*":
            i += 2
            while i + 1 < n and not (text[i] == "*" and text[i + 1] == "/"):
                i += 1
            i = min(i + 2, n)
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def fragment_lines(text: str) -> list[str]:
    return [line.strip() for line in text.splitlines() if line.strip()]


def parse_header_oracle(entry: Path) -> tuple[int | None, str | None]:
    expected_exit: int | None = None
    expected_output: str | None = None
    text = entry.read_text(encoding="utf-8", errors="replace")
    for line in text.splitlines():
        trimmed = line.strip()
        if not trimmed.startswith("//"):
            continue
        comment = trimmed[2:].strip()
        if comment.startswith("Expected exit:"):
            exit_str = comment[len("Expected exit:") :]
            annotation = exit_str.split(" = ", 1)[0].strip()
            if "." in annotation:
                left, right = annotation.split(".", 1)
                if not right or right[0].isspace():
                    digits = left.strip()
                else:
                    digits = annotation.rstrip(".")
            else:
                digits = annotation.rstrip(".")
            try:
                expected_exit = int(digits, 10)
            except ValueError:
                pass
        elif comment.startswith("Expected output contains:"):
            expected_output = comment[len("Expected output contains:") :].strip()
    return expected_exit, expected_output


def parse_bound_targets(build_stripped: str) -> list[str]:
    targets: list[str] = []
    seen: set[str] = set()
    for slot in build_stripped.split(","):
        if "::" not in slot:
            continue
        target, name = slot.strip().split("::", 1)
        target = target.rstrip()
        if (
            name.lstrip() == "ProgramEntry"
            and target
            and target[0].isascii()
            and target[0].islower()
            and all(c.isascii() and (c.isalnum() or c == "_") for c in target)
            and target not in seen
        ):
            seen.add(target)
            targets.append(target)
    return sorted(targets)


@dataclass
class Oracle:
    expected_exit: int | None = None
    expected_trap: bool = False
    expected_stdout: bytes | None = None
    expected_stdout_contains: str | None = None
    expected_stderr: bytes | None = None
    output_files: dict[str, bytes | None] = field(default_factory=dict)

    def is_empty(self) -> bool:
        return (
            self.expected_exit is None
            and not self.expected_trap
            and self.expected_stdout is None
            and self.expected_stdout_contains is None
            and self.expected_stderr is None
            and not self.output_files
        )


@dataclass(frozen=True)
class RejectionSite:
    file: Path
    line: int
    column: int

    def diagnostic_file(self, directory: PurePath) -> PurePath:
        file = directory / self.file
        # The Windows compiler omits the verbatim prefix when displaying a path.
        if isinstance(file, PureWindowsPath):
            rendered = file.as_posix()
            if rendered.startswith("//?/UNC/"):
                return PureWindowsPath("//" + rendered.removeprefix("//?/UNC/"))
            return PureWindowsPath(rendered.removeprefix("//?/"))
        return file

    @classmethod
    def from_manifest(cls, manifest: dict, path: Path) -> RejectionSite | None:
        if "rejection_at" not in manifest:
            return None
        value = manifest["rejection_at"]
        if (
            not isinstance(value, dict)
            or value.keys() != {"file", "line", "column"}
            or not isinstance(value["file"], str)
            or any(type(value[key]) is not int or value[key] <= 0 for key in ("line", "column"))
        ):
            raise ValueError(f"{path}: rejection_at requires a file and positive line and column")
        file = Path(value["file"])
        if not file.parts or file.anchor or ".." in file.parts:
            raise ValueError(f"{path}: rejection_at requires a sample-relative file")
        return cls(file, value["line"], value["column"])


@dataclass
class SampleProject:
    directory: Path
    rel_path: str
    category: str
    role: str
    entry_name: str | None
    product_entry_name: str | None
    source_check_entry_name: str | None
    pkg_entry_fallback: bool
    package_workflow: str
    psi_work_budget: int | None
    has_custom_source_inputs: bool
    output_files_decl: dict[str, str | None]
    cli_args: list[str]
    rejection: list[str]
    rejection_any: list[str]
    rejection_casefold: bool
    rejection_at: RejectionSite | None
    native_rejection: list[str] | None
    bound_targets: list[str]
    has_input: bool
    input_bytes: bytes | None


def has_project_descriptor(directory: Path) -> bool:
    return (directory / "build.omg").is_file() or (directory / "sample.json").is_file()


def load_sample_project(directory: Path, repo: Path) -> SampleProject:
    rel_path = directory.relative_to(repo).as_posix()
    parts = rel_path.split("/")
    category = parts[2] if len(parts) > 2 and parts[0] == "samples" and parts[1] == "spec" else parts[0]

    meta_path = directory / "sample.json"
    meta: dict = {}
    if meta_path.is_file():
        meta = json.loads(meta_path.read_text(encoding="utf-8"))

    build_file = directory / "build.omg"
    build_raw = build_file.read_text(encoding="utf-8", errors="replace") if build_file.is_file() else None
    build = strip_comments(build_raw or "")

    diag_file: Path | None = None
    for name in REJECTION_FILES:
        cand = directory / name
        if cand.is_file():
            diag_file = cand
            break

    dependency = (directory.parent / "build.omg").is_file()
    dir_name = directory.name
    is_negative = (
        dir_name in {"invalid", "intended_invalid", "out_of_bounds"}
        or dir_name.startswith("invalid_")
        or (not dependency and "fail" in parts)
        or (diag_file is not None and any(p in {"controls", "fail"} for p in parts))
    )

    if is_negative:
        inferred = "intended-invalid"
    elif rel_path.startswith("source/library") or "Build::package" in build:
        inferred = "library"
    elif "ProgramEntry" not in build:
        inferred = "check-only"
    elif "Build::application" in build:
        inferred = "program"
    else:
        inferred = "example"

    raw_role = meta.get("role", inferred)
    role = "intended-invalid" if raw_role == "invalid-control" else str(raw_role)

    if isinstance(meta.get("rejection_contains"), list):
        rejection = [str(x) for x in meta["rejection_contains"]]
    elif role == "intended-invalid" and diag_file is not None:
        rejection = fragment_lines(diag_file.read_text(encoding="utf-8", errors="replace"))
    else:
        rejection = []

    rejection_any = (
        [str(x) for x in meta["rejection_any_contains"]]
        if isinstance(meta.get("rejection_any_contains"), list)
        else []
    )
    rejection_casefold = bool(meta.get("rejection_casefold", False))
    package_workflow = str(meta.get("package_workflow", "locked"))
    raw_budget = meta.get("psi_work_budget")
    psi_work_budget = int(raw_budget) if isinstance(raw_budget, int) and raw_budget > 0 else None
    has_custom_source_inputs = "source_inputs" in meta
    output_files_decl = meta.get("output_files") if isinstance(meta.get("output_files"), dict) else {}
    cli_args = [str(x) for x in meta.get("cli_args", [])] if isinstance(meta.get("cli_args"), list) else []

    omg_files = sorted(
        entry.name
        for entry in directory.iterdir()
        if entry.is_file() and entry.name.endswith(".omg") and entry.name != "build.omg"
    )
    sole_or_main = (
        "main.omg"
        if (directory / "main.omg").is_file()
        else (omg_files[0] if len(omg_files) == 1 else None)
    )

    if isinstance(meta.get("entry"), str):
        entry_name: str | None = meta["entry"]
    elif role == "intended-invalid" and build_raw is not None:
        entry_name = "build.omg"
    elif sole_or_main is not None:
        entry_name = sole_or_main
    elif role == "check-only" and package_workflow == "locked" and build_raw is not None:
        entry_name = "build.omg"
    else:
        entry_name = None

    product_entry_name = "build.omg" if build_raw is not None else entry_name

    # source/ project_loader.omg skips checking package sources when build.omg
    # uses BuildProduct::Package with no `use` statements and no `Build::bind`.
    is_pkg_no_use = (
        entry_name == "build.omg"
        and "BuildProduct::Package" in build
        and "Build::bind" not in build
        and not re.search(r"(?:^|\s)use\s+", build)
        and sole_or_main is not None
    )
    if is_pkg_no_use:
        source_check_entry_name = sole_or_main
        pkg_entry_fallback = True
    else:
        source_check_entry_name = entry_name
        pkg_entry_fallback = False

    native_rej_path = directory / NATIVE_REJECTION_FILE
    native_rejection = (
        fragment_lines(native_rej_path.read_text(encoding="utf-8", errors="replace"))
        if native_rej_path.is_file()
        else None
    )

    bound_targets = parse_bound_targets(build)
    input_path = directory / "input.txt"
    has_input = input_path.is_file()
    input_bytes = input_path.read_bytes() if has_input else None

    return SampleProject(
        directory=directory,
        rel_path=rel_path,
        category=category,
        role=role,
        entry_name=entry_name,
        product_entry_name=product_entry_name,
        source_check_entry_name=source_check_entry_name,
        pkg_entry_fallback=pkg_entry_fallback,
        package_workflow=package_workflow,
        psi_work_budget=psi_work_budget,
        has_custom_source_inputs=has_custom_source_inputs,
        output_files_decl=output_files_decl,
        cli_args=cli_args,
        rejection=rejection,
        rejection_any=rejection_any,
        rejection_casefold=rejection_casefold,
        rejection_at=RejectionSite.from_manifest(meta, meta_path),
        native_rejection=native_rejection,
        bound_targets=bound_targets,
        has_input=has_input,
        input_bytes=input_bytes,
    )


def discover_spec_samples(
    search_root: Path,
    repo: Path,
    filters: list[str],
    exact: bool,
    regexes: list[str],
    categories: list[str],
    roles: list[str],
    include_library: bool,
) -> tuple[list[SampleProject], int]:
    if exact and not filters:
        raise ValueError("--exact requires at least one path in --filter")
    compiled_regexes = [re.compile(pat) for pat in regexes]
    requested = set(filters) if exact else set()
    projects: list[SampleProject] = []
    skipped_library = 0

    stack = [search_root]
    while stack:
        directory = stack.pop()
        if directory != repo and (directory / ".git").exists():
            continue
        has_desc = has_project_descriptor(directory)
        subdirs: list[Path] = []
        for child in directory.iterdir():
            if not child.is_dir():
                continue
            if child.name in {".git", "target"}:
                continue
            if has_desc and child.name == "build":
                continue
            subdirs.append(child)
        subdirs.sort()
        for sub in reversed(subdirs):
            stack.append(sub)

        if not has_desc:
            continue
        rel = directory.relative_to(repo).as_posix()
        if exact:
            selected = rel in requested
        else:
            selected = not filters or any(frag in rel for frag in filters)
        if not selected:
            continue
        if compiled_regexes and not any(rx.search(rel) for rx in compiled_regexes):
            continue

        proj = load_sample_project(directory, repo)
        if categories and proj.category not in categories:
            continue
        if roles and proj.role not in roles:
            continue
        if proj.role == "library" and not include_library:
            skipped_library += 1
            continue
        requested.discard(rel)
        projects.append(proj)

    if requested:
        missing = ", ".join(sorted(requested))
        raise ValueError(f"no sample project matched exact paths: {missing}")

    projects.sort(key=lambda p: p.rel_path)
    return projects, skipped_library


def load_oracle(project: SampleProject, target: str) -> Oracle:
    oracle = Oracle()
    if project.entry_name is not None:
        entry_path = project.directory / project.entry_name
        if entry_path.is_file():
            oracle.expected_exit, oracle.expected_stdout_contains = parse_header_oracle(entry_path)

    for fname in (f"expected_native_exit.{target}.txt", "expected_native_exit.txt"):
        p = project.directory / fname
        if p.is_file():
            raw = p.read_text(encoding="utf-8", errors="replace").strip()
            if raw == "trap":
                oracle.expected_trap = True
                oracle.expected_exit = None
            else:
                oracle.expected_trap = False
                oracle.expected_exit = int(raw, 10)
            break

    stdout_path = project.directory / "expected_stdout.txt"
    if stdout_path.is_file():
        oracle.expected_stdout = stdout_path.read_bytes()
    stderr_path = project.directory / "expected_stderr.txt"
    if stderr_path.is_file():
        oracle.expected_stderr = stderr_path.read_bytes()

    for guest_rel, fixture_rel in project.output_files_decl.items():
        if fixture_rel is None:
            oracle.output_files[guest_rel] = None
        else:
            fpath = project.directory / fixture_rel
            oracle.output_files[guest_rel] = fpath.read_bytes() if fpath.is_file() else b""
    return oracle


def decode_text(data: bytes) -> str:
    return data.decode("utf-8", errors="replace")


def normalize_win_exit(code: int | None) -> int | None:
    if code is None:
        return None
    if platform.system() == "Windows" and code >= 0x80000000:
        return code - 0x100000000
    return code


def is_native_trap_exit(raw_code: int | None) -> bool:
    if raw_code is None:
        return False
    if raw_code < 0:
        return platform.system() != "Windows" or (raw_code & 0xFFFFFFFF) in WINDOWS_TRAP_CODES
    return (raw_code & 0xFFFFFFFF) in WINDOWS_TRAP_CODES


def run_cmd(
    argv: list[str],
    cwd: Path,
    timeout: int | None,
    env: dict[str, str],
    stdin_bytes: bytes | None = None,
) -> tuple[int | None, bytes, bytes, bool]:
    try:
        res = subprocess.run(
            argv,
            cwd=cwd,
            input=stdin_bytes,
            stdin=subprocess.DEVNULL if stdin_bytes is None else None,
            capture_output=True,
            timeout=timeout,
            env=env,
        )
        return res.returncode, res.stdout, res.stderr, False
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout or b""
        err = exc.stderr or b""
        if isinstance(out, str):
            out = out.encode("utf-8", errors="replace")
        if isinstance(err, str):
            err = err.encode("utf-8", errors="replace")
        return None, out, err, True
    except OSError as exc:
        return None, b"", str(exc).encode("utf-8", errors="replace"), False


def link_dir(src: Path, dst: Path) -> None:
    if platform.system() == "Windows":
        res = subprocess.run(
            ["cmd", "/c", "mklink", "/J", str(dst), str(src)],
            stdin=subprocess.DEVNULL,
            capture_output=True,
        )
        if res.returncode == 0:
            return
    dst.symlink_to(src, target_is_directory=True)


def setup_omega_run_dir(scratch: Path) -> None:
    link_dir(REPO / "source", scratch / "source")
    link_dir(REPO / "samples", scratch / "samples")


def collect_output_files(run_dir: Path, decl: dict[str, str | None]) -> dict[str, bytes | None]:
    collected: dict[str, bytes | None] = {}
    for guest_rel in decl:
        target = run_dir / guest_rel
        collected[guest_rel] = target.read_bytes() if target.is_file() else None
    return collected


def check_oracle(
    oracle: Oracle,
    exit_code: int | None,
    trap: bool,
    stdout: bytes,
    stderr: bytes,
    files: dict[str, bytes | None] | None,
    mask_255: bool = False,
) -> str | None:
    if oracle.expected_trap:
        if not trap:
            return f"expected Trap, got exit {exit_code}"
    elif oracle.expected_exit is not None:
        exp = oracle.expected_exit & 255 if mask_255 else oracle.expected_exit
        if exit_code != exp:
            return f"expected exit {exp}, got {exit_code}"
    if oracle.expected_stdout is not None:
        if stdout != oracle.expected_stdout:
            return f"expected stdout mismatch (got {len(stdout)}B vs {len(oracle.expected_stdout)}B)"
    elif oracle.expected_stdout_contains:
        if oracle.expected_stdout_contains.encode("utf-8") not in stdout:
            return f"expected stdout containing {oracle.expected_stdout_contains!r}"
    if oracle.expected_stderr is not None and stderr != oracle.expected_stderr:
        return f"expected stderr mismatch (got {len(stderr)}B vs {len(oracle.expected_stderr)}B)"
    if files is not None:
        for name, exp_bytes in oracle.output_files.items():
            got = files.get(name)
            if exp_bytes is None and got is not None:
                return f"output file {name} should be absent"
            if exp_bytes is not None and got is None:
                return f"output file {name} missing"
            if exp_bytes is not None and got != exp_bytes:
                return f"output file {name} content mismatch"
    return None


def unjudged_refusal(diagnostics: str) -> str | None:
    for line in diagnostics.splitlines():
        stripped = line.lstrip()
        candidates = [stripped]
        if stripped.startswith("error:"):
            candidates.append(stripped[len("error:") :].lstrip())
            m_comp = SOURCE_COMPILER_ERR_RE.match(stripped)
            if m_comp:
                candidates.append(m_comp.group("msg").lstrip())
            else:
                m_simp = SOURCE_SIMPLE_ERR_RE.match(stripped)
                if m_simp:
                    candidates.append(m_simp.group("msg").lstrip())
        if any(cand.startswith(p) for cand in candidates for p in UNJUDGED_PREFIXES) or any(
            s in line for s in UNJUDGED_SUBSTRINGS
        ):
            return line.strip()
    return None


def source_error_record(line: str, entry: str | None) -> tuple[str, int | None, str] | None:
    # The CLI echoes its unquoted input. A POSIX filename may contain the
    # message separator or even text shaped like a stage record.
    if not line.startswith("error:"):
        return None
    fields = line.split(maxsplit=2)
    detailed = None
    if entry is not None and len(fields) == 3 and fields[0] == "error:":
        _, cmd, rest = fields
        if rest.startswith(entry + ":"):
            msg = rest[len(entry) + 1 :].lstrip()
            return map_simple_source_stage(cmd, msg), None, msg
        if rest.startswith(entry + " "):
            detailed = SOURCE_ERROR_DETAILS.fullmatch(rest[len(entry) :].lstrip())
    if detailed is None:
        detailed = SOURCE_COMPILER_ERR_RE.match(line)
    if detailed:
        code = int(detailed["code"])
        msg = detailed["msg"]
        return map_source_stage(detailed["stage"].strip(), code, msg), code, msg
    simple = SOURCE_SIMPLE_ERR_RE.match(line)
    if simple:
        msg = simple["msg"]
        return map_simple_source_stage(simple["cmd"], msg), None, msg
    return None


def rejection_reasons(diagnostics: str, *, source_entry: str | None = None) -> str:
    """Exclude source locations from sample expectations, as the Rust sample gate does."""
    messages = []
    for line in diagnostics.splitlines():
        stripped = line.lstrip()
        if source_entry is not None:
            record = source_error_record(stripped, source_entry)
            if record:
                messages.append(record[2])
                continue
        if RUST_LOCATION_LINE_RE.fullmatch(stripped):
            continue
        if match := RUST_ERROR_LOCATION_RE.match(stripped):
            line = stripped[match.end() :]
        messages.append(line)
    return "\n".join(messages)


def judge_rejection(project: SampleProject, diagnostics: str, *, source_entry: str | None = None) -> str | None:
    reasons = rejection_reasons(diagnostics, source_entry=source_entry)
    mismatch = match_rejection_fragments(project, reasons)
    site = project.rejection_at
    if mismatch or site is None:
        return mismatch

    # The caller passes a repository-relative entry. A basename alone cannot
    # distinguish the project file from an import with the same name.
    paths = {site.diagnostic_file(project.directory), Path(project.rel_path) / site.file}
    coordinates = f":{site.line}:{site.column}"

    def at_site(position: str) -> bool:
        return position.endswith(coordinates) and Path(position.removesuffix(coordinates)) in paths

    # A note or warning starts another diagnostic. Its position or wording
    # cannot complete an error at a different site.
    for block in re.split(r"(?m)(?=^[ \t]*(?:error|warning|note):)", diagnostics):
        lines = [line.strip() for line in block.strip().splitlines()]
        if not lines or not lines[0].startswith("error: "):
            continue
        error = lines[0][len("error: "):]
        inline_end = next((m.end() for m in re.finditer(": ", error) if at_site(error[:m.start()])), None)
        if inline_end is not None:
            lines[0] = error[inline_end:]
        elif not any(
            at_site(match["position"])
            for line in lines[1:]
            if (match := RUST_LOCATION_LINE_RE.fullmatch(line))
        ):
            continue
        block_reasons = rejection_reasons("\n".join(lines), source_entry=source_entry)
        if match_rejection_fragments(project, block_reasons) is None:
            return None
    return f"missing expected rejection at {site.file}:{site.line}:{site.column}"


def match_rejection_fragments(project: SampleProject, diagnostics: str) -> str | None:
    if not project.rejection and not project.rejection_any:
        return "intended-invalid sample requires diagnostic expectations"
    if any(not f.strip() for f in project.rejection + project.rejection_any):
        return "intended-invalid diagnostic expectations contain a blank fragment"
    unjudged = unjudged_refusal(diagnostics)
    if unjudged:
        return f"refused without a verdict: {unjudged}"
    hay = diagnostics.lower() if project.rejection_casefold else diagnostics
    for frag in project.rejection:
        needle = frag.lower() if project.rejection_casefold else frag
        if needle not in hay:
            return f"missing rejection fragment {frag!r}"
    if project.rejection_any and not any(
        (frag.lower() if project.rejection_casefold else frag) in hay
        for frag in project.rejection_any
    ):
        return f"missing any rejection fragment {project.rejection_any!r}"
    return None


def parse_rust_psi_stderr(stderr_bytes: bytes) -> tuple[bytes, str, int | None, bool]:
    """Separate guest stderr from Rust's trailing ``Psi exit ...`` status line."""
    text = decode_text(stderr_bytes)
    lines = text.splitlines(keepends=True)
    if not lines:
        return b"", "unknown", None, False
    last = lines[-1].strip()
    m = RUST_PSI_EXIT_RE.match(last)
    if m:
        guest_err = "".join(lines[:-1]).encode("utf-8", errors="replace")
        return guest_err, "exit", int(m.group(1), 10), False
    if last.startswith("Psi crash:"):
        guest_err = "".join(lines[:-1]).encode("utf-8", errors="replace")
        return guest_err, last, None, "Trap" in last
    if last.startswith("Psi:") or last.startswith("Psi execution FAILED:"):
        guest_err = "".join(lines[:-1]).encode("utf-8", errors="replace")
        return guest_err, last, None, False
    return stderr_bytes, "unknown", None, False


RECOGNIZED_COMPILER_STAGES = {
    "lex",
    "parse",
    "index",
    "mono",
    "lower",
    "check",
    "psi_opt",
    "emit",
}


def first_source_record(stderr_text: str, entry: str | None) -> tuple[str, int | None, str] | None:
    # A numbered compiler diagnostic carries the stage used by the comparison
    # report, even when a simpler error appeared before it.
    first_simple = None
    for line in stderr_text.splitlines():
        record = source_error_record(line.strip(), entry)
        if record:
            if record[1] is not None:
                return record
            if first_simple is None:
                first_simple = record
    return first_simple


def has_recognized_source_diagnostic(stderr_text: str, *, entry: str | None = None) -> bool:
    if "Traceback (most recent call last):" in stderr_text:
        return False
    record = first_source_record(stderr_text, entry)
    return record is not None and record[0] in RECOGNIZED_COMPILER_STAGES


def parse_source_diagnostic(
    stderr_text: str,
    exit_code: int | None,
    timed_out: bool,
    default_stage: str = "check",
    *,
    entry: str | None = None,
) -> tuple[str, int | None, str]:
    if timed_out:
        return default_stage, None, "process timed out"
    if exit_code == 64:
        first = next((l.strip() for l in stderr_text.splitlines() if l.strip()), "usage or unsupported CLI flag")
        return "cli", None, first
    record = first_source_record(stderr_text, entry)
    if record:
        return record
    first = next(
        (l.strip() for l in stderr_text.splitlines() if l.strip() and not l.lstrip().startswith("note:")),
        f"exit {exit_code}",
    )
    return default_stage, None, first


def map_source_stage(raw_stage: str, code: int, msg: str) -> str:
    low = msg.lower()
    if "arena slab capacity" in low or "pool capacity" in low:
        return "loader" if "pool" in low else raw_stage if raw_stage in STAGE_ORDER else "check"
    if code in (165, 189, 190):
        return "psi_opt"
    if code in (25, 26, 27, 28, 31, 32):
        return "mono"
    if code == 198 or "psi work budget" in low:
        return "psi_run"
    if raw_stage == "psi":
        return "psi_opt"
    if raw_stage in STAGE_ORDER:
        return raw_stage
    return "check"


def map_simple_source_stage(cmd: str, msg: str) -> str:
    low = msg.lower()
    if "emission failed" in low or "validator" in low or cmd == "emit" or "streaming" in low:
        return "emit"
    if cmd in {"io", "build", "dep", "pool", "path", "load"}:
        if "cannot parse" in low and cmd != "build":
            return "parse"
        return "loader"
    if cmd == "run" or "psi " in low:
        return "psi_run"
    return "check"


def first_error_line(diagnostics: str) -> str | None:
    for line in diagnostics.splitlines():
        stripped = line.strip()
        if stripped.startswith("error:"):
            return stripped
    return None


def parse_rust_diagnostic(
    stderr_text: str,
    exit_code: int | None,
    timed_out: bool,
    default_stage: str = "check",
) -> tuple[str, int | None, str]:
    if timed_out:
        return default_stage, None, "process timed out"
    if exit_code == 64:
        return "cli", None, next((l.strip() for l in stderr_text.splitlines() if l.strip()), "exit 64")
    error = first_error_line(stderr_text)
    first = error.removeprefix("error:").strip() if error else ""
    if not first:
        first = next((line.strip() for line in stderr_text.splitlines() if line.strip()), "")
    low = first.lower()
    if "expected " in low and " found " in low or "syntax" in low:
        stage = "parse"
    elif "unknown " in low or "unresolved" in low:
        stage = "index"
    elif "psi " in low:
        stage = "psi_run"
    else:
        stage = default_stage
    return stage, None, first or f"exit {exit_code}"


def normalize_message(msg: str) -> str:
    # Strip backticked identifiers while keeping error codes, numbers, and bit widths.
    out = re.sub(r"`[^`]+`", "<name>", msg)
    out = re.sub(r"samples/spec/[^\s:]+", "<sample>", out)
    out = re.sub(r"[A-Za-z]:\\[^\s:]+", "<path>", out)
    out = re.sub(r"\bpos=\d+\b", "pos=<n>", out)
    out = re.sub(r"\bline \d+(?::\d+)?\b", "line <n>", out)
    out = re.sub(r"\s+", " ", out).strip()
    return out[:180]


def make_cluster_id(stage: str, err_code: int | None, msg: str) -> tuple[str, str]:
    norm = normalize_message(msg)
    if err_code is not None:
        return f"{stage}:err={err_code}:{norm}", norm
    return f"{stage}:{norm}", norm


def build_omega_cli(rust_cli: Path, build_dir: Path, timeout: int | None) -> Path:
    env = os.environ.copy()
    env["OMEGA_LIBRARY_ROOT"] = str(LIBRARY_ROOT)
    code, out, err, timed_out = run_cmd(
        [str(rust_cli), "build", "--build-dir", str(build_dir), "source/application/build.omg"],
        cwd=REPO,
        timeout=timeout,
        env=env,
    )
    if timed_out or code != 0:
        raise RuntimeError(
            f"failed to build source/application/build.omg (exit={code}, timeout={timed_out}):\n"
            f"{decode_text(out)}\n{decode_text(err)}"
        )
    stdout_text = decode_text(out)
    prefix = "published native output to "
    for line in stdout_text.splitlines():
        if line.startswith(prefix):
            raw_path = line[len(prefix) :].strip()
            cand = Path(raw_path)
            if not cand.is_absolute():
                cand = (REPO / cand).resolve()
            if cand.is_file():
                return cand
    for name in ("omega.exe", "omega"):
        cand = build_dir / name
        if cand.is_file():
            return cand
    raise RuntimeError(f"built source/ CLI binary not found in {build_dir}\n{stdout_text}")


def find_rust_published_exe(stdout_text: str, build_dir: Path) -> Path | None:
    prefix = "published native output to "
    for line in stdout_text.splitlines():
        if line.startswith(prefix):
            raw = line[len(prefix) :].strip()
            p = Path(raw)
            if not p.is_absolute():
                p = (REPO / p).resolve()
            if p.is_file():
                return p
    for child in build_dir.iterdir():
        if child.is_file() and child.suffix in {"", ".exe"} and child.name != ".omega":
            return child
    return None


def find_source_published_exe(build_dir: Path, target: str) -> Path | None:
    fname = "omega-out.exe" if target.startswith("windows") else "omega-out"
    p = build_dir / fname
    return p if p.is_file() else None


def evaluate_sample(
    project: SampleProject,
    rust_cli: Path,
    omega_cli: Path | None,
    target: str,
    mode: str,
    cross_check: bool,
    timeout: int,
    rust_only: bool = False,
) -> dict:
    plumbing_notes: list[str] = []
    if project.pkg_entry_fallback:
        plumbing_notes.append("pkg_entry_fallback")
    if project.has_custom_source_inputs:
        plumbing_notes.append("custom_source_inputs")
    if project.has_input:
        plumbing_notes.append("stdin_gap")

    rust_res: dict = {
        "status": "pending",
        "check_exit": None,
        "psi_exit": None,
        "native_exit": None,
        "stage": None,
        "err_code": None,
        "detail": "",
    }
    omega_res: dict = {
        "status": "pending",
        "check_exit": None,
        "psi_exit": None,
        "native_exit": None,
        "stage": None,
        "err_code": None,
        "detail": "",
        "plumbing_notes": plumbing_notes,
    }

    base_res = {
        "sample": project.rel_path,
        "category": project.category,
        "role": project.role,
        "entry": project.entry_name,
        "bound_targets": project.bound_targets,
        "parity_status": "agree",
        "rust": rust_res,
        "omega": omega_res,
        "cluster_id": None,
        "cluster_stage": None,
        "cluster_err_code": None,
        "cluster_norm_msg": None,
    }

    if project.entry_name is None or project.product_entry_name is None:
        rust_res.update(status="fail", stage="loader", detail="missing unambiguous entry")
        omega_res.update(status="fail", stage="loader", detail="missing unambiguous entry")
        cid, norm = make_cluster_id("loader", None, "missing unambiguous entry")
        base_res.update(
            parity_status="both_fail",
            cluster_id=cid,
            cluster_stage="loader",
            cluster_norm_msg=norm,
        )
        return base_res

    env = os.environ.copy()
    env["OMEGA_LIBRARY_ROOT"] = str(LIBRARY_ROOT)
    rel_entry = f"{project.rel_path}/{project.entry_name}"
    rel_product = f"{project.rel_path}/{project.product_entry_name}"
    rel_source_check = (
        f"{project.rel_path}/{project.source_check_entry_name}"
        if project.source_check_entry_name
        else rel_entry
    )

    # 1. intended-invalid role
    if project.role == "intended-invalid":
        chk_args = filter_cli_args(project.cli_args, "check")
        r_cmd = [str(rust_cli), "--check", "--target", target, *chk_args, rel_entry]
        r_code, r_out, r_err, r_to = run_cmd(r_cmd, REPO, timeout, env)
        rust_res["check_exit"] = r_code

        r_diag = decode_text(r_err)
        rust_res["first_diagnostic"] = first_error_line(r_diag)
        if r_to:
            r_rej_err = "timed out"
        elif r_code != 1:
            r_rej_err = f"expected rejection exit 1, got {r_code}"
        else:
            r_rej_err = judge_rejection(project, r_diag)
        if r_rej_err is None:
            rust_res["status"] = "rejected"
        else:
            stage, code, msg = parse_rust_diagnostic(r_diag, r_code, r_to, default_stage="check")
            rust_res.update(status="fail", stage=stage, err_code=code, detail=r_rej_err)

        r_ok = rust_res["status"] == "rejected"
        if rust_only or omega_cli is None:
            omega_res["status"] = "skipped"
            if r_ok:
                base_res["parity_status"] = "rust_only_pass"
            else:
                base_res["parity_status"] = "rust_fail"
                c_stage = rust_res["stage"] or "check"
                cid, norm = make_cluster_id(c_stage, None, rust_res["detail"])
                base_res.update(cluster_id=cid, cluster_stage=c_stage, cluster_norm_msg=norm)
            return base_res

        o_cmd = [str(omega_cli), "--check", "--target", target, *chk_args, rel_source_check]
        o_code, o_out, o_err, o_to = run_cmd(o_cmd, REPO, timeout, env)
        omega_res["check_exit"] = o_code
        o_diag = decode_text(o_err)
        omega_res["first_diagnostic"] = first_error_line(o_diag)

        if o_to:
            omega_res.update(status="crash", stage="check", detail="timed out")
        elif o_code == 0:
            omega_res.update(status="false_accept", stage="parity", detail="source/ accepted intended-invalid sample (exit 0)")
        elif o_code == 64:
            stage, code, msg = parse_source_diagnostic(o_diag, o_code, False, default_stage="cli")
            omega_res.update(status="usage_or_cli_gap", stage=stage, err_code=code, detail=msg)
        elif o_code != 1:
            stage, code, msg = parse_source_diagnostic(o_diag, o_code, False, default_stage="check")
            omega_res.update(status="crash", stage=stage, err_code=code, detail=f"exit {o_code}: {msg}")
        else:
            stage, code, msg = parse_source_diagnostic(o_diag, o_code, False, entry=rel_source_check)
            o_reasons = rejection_reasons(o_diag, source_entry=rel_source_check)
            unjudged = unjudged_refusal(o_reasons)
            low_diag = o_reasons.lower()
            if stage == "loader" or "arena slab capacity" in low_diag or "pool capacity" in low_diag:
                omega_res.update(status="capacity_or_loader_fail", stage=stage, err_code=code, detail=msg)
            elif unjudged:
                omega_res.update(
                    status="fail",
                    stage=stage,
                    err_code=code,
                    detail=f"refused without a verdict: {unjudged}",
                )
            elif not has_recognized_source_diagnostic(o_diag, entry=rel_source_check):
                omega_res.update(
                    status="crash",
                    stage=stage,
                    err_code=code,
                    detail=f"unrecognized exit 1 failure: {msg}",
                )
            else:
                o_rej_err = judge_rejection(project, o_diag, source_entry=rel_source_check)
                if o_rej_err is None:
                    omega_res.update(status="reject_exact", stage=stage, err_code=code, detail=msg)
                else:
                    omega_res.update(status="reject_semantic", stage=stage, err_code=code, detail=msg, oracle_mismatch=o_rej_err)

        o_ok = omega_res["status"] in {"reject_exact", "reject_semantic"}
        if r_ok and o_ok:
            base_res["parity_status"] = "agree" if omega_res["status"] == "reject_exact" else "reject_semantic"
        elif r_ok and not o_ok:
            base_res["parity_status"] = "omega_fail"
            c_stage = omega_res["stage"] or "parity"
            c_code = omega_res["err_code"]
            c_msg = omega_res["detail"] or "false accept"
            cid, norm = make_cluster_id(c_stage, c_code, c_msg)
            base_res.update(cluster_id=cid, cluster_stage=c_stage, cluster_err_code=c_code, cluster_norm_msg=norm)
        elif not r_ok and o_ok:
            base_res["parity_status"] = "rust_fail"
            c_stage = rust_res["stage"] or "check"
            cid, norm = make_cluster_id(c_stage, None, rust_res["detail"])
            base_res.update(cluster_id=cid, cluster_stage=c_stage, cluster_norm_msg=norm)
        else:
            base_res["parity_status"] = "both_fail"
            c_stage = omega_res["stage"] or rust_res["stage"] or "check"
            c_code = omega_res["err_code"]
            c_msg = omega_res["detail"] or rust_res["detail"]
            cid, norm = make_cluster_id(c_stage, c_code, c_msg)
            base_res.update(cluster_id=cid, cluster_stage=c_stage, cluster_err_code=c_code, cluster_norm_msg=norm)
        return base_res

    # 2. Target filtering (not-host-runnable)
    host_runnable = not (
        project.rel_path.startswith("samples/programs/uefi/")
        or (project.bound_targets and target not in project.bound_targets)
    )
    if not host_runnable and not cross_check:
        rust_res["status"] = "not-host-runnable"
        omega_res["status"] = "skipped" if rust_only else "not-host-runnable"
        base_res["parity_status"] = "not_host_runnable"
        return base_res

    effective_target = target if host_runnable else project.bound_targets[0]

    # 3. Native-only rejection (`expected_native_error.txt`)
    if mode == "full" and host_runnable and project.native_rejection is not None:
        return evaluate_native_rejection(
            base_res, project, rust_cli, omega_cli, effective_target, timeout, env, rel_entry, rel_product, rel_source_check, rust_only=rust_only
        )

    # 4. Check-only / library / cross-check / `--mode check`
    source_only_role = project.role in {"check-only", "library"}
    if mode == "check" or source_only_role or not host_runnable:
        r_check_target = rel_entry if (source_only_role or project.native_rejection is not None) else rel_product
        o_check_target = rel_source_check if (source_only_role or project.native_rejection is not None) else rel_product
        # If product_entry is a BuildProduct::Package with no `use`, source/ needs sole_or_main.
        if project.pkg_entry_fallback and project.source_check_entry_name:
            o_check_target = rel_source_check

        chk_args = filter_cli_args(project.cli_args, "check")
        r_code, _, r_err, r_to = run_cmd(
            [str(rust_cli), "--check", "--target", effective_target, *chk_args, r_check_target],
            REPO, timeout, env,
        )
        rust_res["check_exit"] = r_code
        if not r_to and r_code == 0:
            rust_res["status"] = "checked"
        else:
            st, cd, msg = parse_rust_diagnostic(decode_text(r_err), r_code, r_to, default_stage="check")
            rust_res.update(status="fail", stage=st, err_code=cd, detail=msg)

        if rust_only or omega_cli is None:
            omega_res["status"] = "skipped"
            return finalize_positive_verdict(base_res, rust_only=True)

        o_code, _, o_err, o_to = run_cmd(
            [str(omega_cli), "--check", "--target", effective_target, *chk_args, o_check_target],
            REPO, timeout, env,
        )
        omega_res["check_exit"] = o_code
        if not o_to and o_code == 0:
            omega_res["status"] = "checked"
        else:
            st, cd, msg = parse_source_diagnostic(decode_text(o_err), o_code, o_to, default_stage="check")
            omega_res.update(status="fail", stage=st, err_code=cd, detail=msg)
        return finalize_positive_verdict(base_res)

    # 5. Full / Psi execution for host-runnable program / example
    oracle = load_oracle(project, effective_target)
    chk_args = filter_cli_args(project.cli_args, "check")

    # First run `--check` on both so check failures are separated cleanly from emit/psi failures.
    r_code, _, r_err, r_to = run_cmd(
        [str(rust_cli), "--check", "--target", effective_target, *chk_args, rel_product],
        REPO, timeout, env,
    )
    rust_res["check_exit"] = r_code
    if r_to or r_code != 0:
        st, cd, msg = parse_rust_diagnostic(decode_text(r_err), r_code, r_to, default_stage="check")
        rust_res.update(status="fail", stage=st, err_code=cd, detail=msg)

    if rust_only or omega_cli is None:
        omega_res["status"] = "skipped"
    else:
        o_code, _, o_err, o_to = run_cmd(
            [str(omega_cli), "--check", "--target", effective_target, *chk_args, rel_product],
            REPO, timeout, env,
        )
        omega_res["check_exit"] = o_code
        if o_to or o_code != 0:
            st, cd, msg = parse_source_diagnostic(decode_text(o_err), o_code, o_to, default_stage="check")
            omega_res.update(status="fail", stage=st, err_code=cd, detail=msg)

    # Run Psi (skip when mode == "full" and sample has no oracle, matching samples.rs).
    no_oracle = not project.has_input and oracle.is_empty()
    is_probe = "probes" in project.rel_path.split("/")
    with tempfile.TemporaryDirectory(prefix="sp_") as tmp_str:
        tmp = Path(tmp_str)
        budget_args = ["--psi-work-budget", str(project.psi_work_budget)] if project.psi_work_budget else []

        r_psi = None
        if (mode == "psi" or not no_oracle) and rust_res["status"] != "fail":
            r_psi = run_rust_psi(
                rust_cli, project, effective_target, rel_product, budget_args, tmp, timeout, env
            )
            rust_res["psi_exit"] = r_psi["exit_code"]
            if r_psi["error"]:
                rust_res.update(status="fail", stage=r_psi["stage"], detail=r_psi["error"])

        o_psi = None
        if (mode == "psi" or not no_oracle) and not rust_only and omega_cli is not None and omega_res["status"] != "fail":
            o_psi = run_omega_psi(
                omega_cli, project, effective_target, rel_product, budget_args, tmp, timeout, env
            )
            omega_res["psi_exit"] = o_psi["exit_code"]
            if o_psi["error"]:
                omega_res.update(
                    status="fail",
                    stage=o_psi["stage"],
                    err_code=o_psi.get("err_code"),
                    detail=o_psi["error"],
                )

        if mode == "psi":
            if rust_res["status"] != "fail" and r_psi is not None:
                o_err_msg = (
                    None
                    if no_oracle
                    else check_oracle(
                        oracle, r_psi["exit_code"], r_psi["trap"], r_psi["stdout"], r_psi["stderr"], r_psi["files"]
                    )
                )
                if o_err_msg:
                    rust_res.update(status="fail", stage="oracle", detail=o_err_msg)
                else:
                    rust_res["status"] = "no-oracle" if no_oracle else "pass"

            if not rust_only and omega_res["status"] != "fail" and o_psi is not None:
                ref_exit = oracle.expected_exit
                if ref_exit is None and r_psi is not None:
                    ref_exit = r_psi.get("exit_code")
                mask_255 = ref_exit is not None and not (0 <= ref_exit <= 255)
                if mask_255 and "exit_truncation_255" not in plumbing_notes:
                    plumbing_notes.append("exit_truncation_255")
                o_err_msg = (
                    None
                    if no_oracle
                    else check_oracle(
                        oracle,
                        o_psi["exit_code"],
                        o_psi["trap"],
                        o_psi["stdout"],
                        o_psi["stderr"],
                        o_psi["files"],
                        mask_255=mask_255,
                    )
                )
                if o_err_msg:
                    omega_res.update(status="fail", stage="oracle", detail=o_err_msg)
                else:
                    omega_res["status"] = "no-oracle" if no_oracle else "pass"

            if not rust_only and rust_res["status"] == "pass" and omega_res["status"] == "pass" and r_psi and o_psi:
                cmp_err = compare_psi_runs(r_psi, o_psi, plumbing_notes)
                if cmp_err:
                    omega_res.update(status="fail", stage="parity", detail=cmp_err)
            return finalize_positive_verdict(base_res, rust_only=rust_only)

        # mode == "full": build native + execute native
        if rust_res["status"] != "fail":
            if no_oracle and is_probe:
                rust_res["status"] = "no-oracle"
            else:
                r_nat = run_rust_native(
                    rust_cli, project, effective_target, rel_product, tmp, timeout, env, run_exe=not no_oracle
                )
                rust_res["native_exit"] = r_nat.get("exit_code")
                if r_nat["error"]:
                    rust_res.update(status="fail", stage=r_nat["stage"], detail=r_nat["error"])
                elif no_oracle:
                    rust_res["status"] = "no-oracle"
                elif r_psi is not None:
                    err_nat = check_oracle(
                        oracle, r_nat["exit_code"], r_nat["trap"], r_nat["stdout"], r_nat["stderr"], r_nat["files"]
                    )
                    err_psi = check_oracle(
                        oracle, r_psi["exit_code"], r_psi["trap"], r_psi["stdout"], r_psi["stderr"], r_psi["files"]
                    )
                    if err_nat:
                        rust_res.update(status="fail", stage="oracle", detail=f"native: {err_nat}")
                    elif err_psi:
                        rust_res.update(status="fail", stage="oracle", detail=f"psi: {err_psi}")
                    else:
                        cmp_err = compare_native_and_psi(r_nat, r_psi)
                        if cmp_err:
                            rust_res.update(status="fail", stage="parity", detail=cmp_err)
                        else:
                            rust_res["status"] = "pass"

        if not rust_only and omega_cli is not None and omega_res["status"] != "fail":
            if no_oracle and is_probe:
                omega_res["status"] = "no-oracle"
            else:
                o_nat = run_omega_native(
                    omega_cli, project, effective_target, rel_product, tmp, timeout, env, run_exe=not no_oracle
                )
                omega_res["native_exit"] = o_nat.get("exit_code")
                if o_nat["error"]:
                    omega_res.update(
                        status="fail",
                        stage=o_nat["stage"],
                        err_code=o_nat.get("err_code"),
                        detail=o_nat["error"],
                    )
                elif no_oracle:
                    omega_res["status"] = "no-oracle"
                elif o_psi is not None:
                    ref_exit = oracle.expected_exit
                    if ref_exit is None:
                        ref_exit = o_nat.get("exit_code")
                    mask_255 = ref_exit is not None and not (0 <= ref_exit <= 255)
                    if mask_255 and "exit_truncation_255" not in plumbing_notes:
                        plumbing_notes.append("exit_truncation_255")
                    err_nat = check_oracle(
                        oracle, o_nat["exit_code"], o_nat["trap"], o_nat["stdout"], o_nat["stderr"], o_nat["files"]
                    )
                    err_psi = check_oracle(
                        oracle,
                        o_psi["exit_code"],
                        o_psi["trap"],
                        o_psi["stdout"],
                        o_psi["stderr"],
                        o_psi["files"],
                        mask_255=mask_255,
                    )
                    if err_nat:
                        omega_res.update(status="fail", stage="oracle", detail=f"native: {err_nat}")
                    elif err_psi:
                        omega_res.update(status="fail", stage="oracle", detail=f"psi: {err_psi}")
                    else:
                        cmp_err = compare_native_and_psi(o_nat, o_psi, mask_psi_255=mask_255)
                        if cmp_err:
                            omega_res.update(status="fail", stage="parity", detail=cmp_err)
                        elif rust_res["status"] == "pass" and r_psi and r_nat:
                            cross_err = compare_native_runs(r_nat, o_nat)
                            if cross_err:
                                omega_res.update(status="fail", stage="parity", detail=cross_err)
                            else:
                                omega_res["status"] = "pass"
                        else:
                            omega_res["status"] = "pass"

    return finalize_positive_verdict(base_res, rust_only=rust_only)


def evaluate_native_rejection(
    base_res: dict,
    project: SampleProject,
    rust_cli: Path,
    omega_cli: Path | None,
    target: str,
    timeout: int,
    env: dict[str, str],
    rel_entry: str,
    rel_product: str,
    rel_source_check: str,
    rust_only: bool = False,
) -> dict:
    rust_res = base_res["rust"]
    omega_res = base_res["omega"]
    fragments = project.native_rejection or []
    if not fragments:
        rust_res.update(status="fail", stage="oracle", detail="expected_native_error.txt pins no fragment")
        omega_res.update(status="fail", stage="oracle", detail="expected_native_error.txt pins no fragment")
        return finalize_positive_verdict(base_res, rust_only=rust_only)

    chk_args = filter_cli_args(project.cli_args, "check")
    bld_args = filter_cli_args(project.cli_args, "build")
    r_chk, _, r_chk_err, r_chk_to = run_cmd(
        [str(rust_cli), "--check", "--target", target, *chk_args, rel_entry],
        REPO, timeout, env,
    )
    rust_res["check_exit"] = r_chk
    if not rust_only and omega_cli is not None:
        o_chk, _, o_chk_err, o_chk_to = run_cmd(
            [str(omega_cli), "--check", "--target", target, *chk_args, rel_source_check],
            REPO, timeout, env,
        )
        omega_res["check_exit"] = o_chk
    else:
        o_chk, o_chk_err, o_chk_to = None, b"", False
        omega_res["status"] = "skipped"

    with tempfile.TemporaryDirectory(prefix="sp_nrej_") as tmp_str:
        tmp = Path(tmp_str)
        if r_chk_to or r_chk != 0:
            st, cd, msg = parse_rust_diagnostic(decode_text(r_chk_err), r_chk, r_chk_to, default_stage="check")
            rust_res.update(status="fail", stage=st, err_code=cd, detail=f"check-fail before native admission: {msg}")
        else:
            rb_dir = tmp / "rust_build"
            rb_dir.mkdir()
            rb_code, rb_out, rb_err, rb_to = run_cmd(
                [str(rust_cli), "build", "--target", target, "--build-dir", str(rb_dir), *bld_args, rel_product],
                REPO, timeout, env,
            )
            rust_res["native_exit"] = rb_code
            rust_reasons = rejection_reasons(decode_text(rb_out) + "\n" + decode_text(rb_err))
            if rb_to:
                rust_res.update(status="fail", stage="emit", detail="native build timed out")
            elif rb_code == 0:
                rust_res.update(status="fail", stage="emit", detail="native build succeeded; expected refusal")
            elif rb_code != 1:
                rust_res.update(status="fail", stage="emit", detail=f"expected native rejection exit 1, got {rb_code}")
            elif unjudged := unjudged_refusal(rust_reasons):
                rust_res.update(status="fail", stage="emit", detail=f"refused without a verdict: {unjudged}")
            elif any(f not in rust_reasons for f in fragments):
                missing = next(f for f in fragments if f not in rust_reasons)
                rust_res.update(status="fail", stage="oracle", detail=f"missing native rejection fragment {missing!r}")
            else:
                rust_res["status"] = "native-rejected"

        if not rust_only and omega_cli is not None:
            if o_chk_to or o_chk != 0:
                st, cd, msg = parse_source_diagnostic(decode_text(o_chk_err), o_chk, o_chk_to, default_stage="check")
                omega_res.update(status="fail", stage=st, err_code=cd, detail=f"check-fail before native admission: {msg}")
            else:
                ob_dir = tmp / "omega_build"
                ob_dir.mkdir()
                ob_code, ob_out, ob_err, ob_to = run_cmd(
                    [str(omega_cli), "build", "--target", target, "--build-dir", str(ob_dir), *bld_args, rel_product],
                    REPO, timeout, env,
                )
                omega_res["native_exit"] = ob_code
                ob_err_text = decode_text(ob_err)
                combined = decode_text(ob_out) + "\n" + ob_err_text
                diag_text = ob_err_text if ob_err_text.strip() else combined
                if ob_to:
                    omega_res.update(status="fail", stage="emit", detail="native build timed out")
                elif ob_code == 0:
                    omega_res.update(status="fail", stage="emit", detail="native build succeeded; expected refusal")
                elif ob_code == 64:
                    st, cd, msg = parse_source_diagnostic(diag_text, ob_code, False, default_stage="cli")
                    omega_res.update(status="usage_or_cli_gap", stage="cli", err_code=cd, detail=msg)
                elif is_native_trap_exit(ob_code) or ob_code != 1:
                    st, cd, msg = parse_source_diagnostic(diag_text, ob_code, False, default_stage="emit", entry=rel_product)
                    omega_res.update(status="crash", stage="emit", err_code=cd, detail=f"exit {ob_code}: {msg}")
                else:
                    st, cd, msg = parse_source_diagnostic(diag_text, ob_code, False, default_stage="emit", entry=rel_product)
                    omega_reasons = rejection_reasons(combined, source_entry=rel_product)
                    low_reasons = omega_reasons.lower()
                    unjudged = unjudged_refusal(omega_reasons)
                    if st == "loader" or "arena slab capacity" in low_reasons or "pool capacity" in low_reasons:
                        omega_res.update(status="capacity_or_loader_fail", stage=st, err_code=cd, detail=msg)
                    elif unjudged:
                        omega_res.update(
                            status="unjudged_refusal",
                            stage=st,
                            err_code=cd,
                            detail=f"refused without a verdict: {unjudged}",
                        )
                    elif not has_recognized_source_diagnostic(diag_text, entry=rel_product):
                        omega_res.update(
                            status="crash",
                            stage="emit",
                            err_code=cd,
                            detail=f"unrecognized exit 1 failure: {msg}",
                        )
                    elif all(f in omega_reasons for f in fragments):
                        omega_res.update(status="native_reject_exact", stage=st, err_code=cd, detail=msg)
                    else:
                        missing = next(f for f in fragments if f not in omega_reasons)
                        omega_res.update(
                            status="native_reject_semantic", stage=st, err_code=cd, detail=msg,
                            oracle_mismatch=f"missing native rejection fragment {missing!r}",
                        )
    return finalize_positive_verdict(base_res, rust_only=rust_only)


def parse_rust_termination_tsv(obs_dir: Path) -> tuple[str, int | None, bool, str | None]:
    tsv = obs_dir / "termination.tsv"
    if not tsv.is_file():
        return "missing", None, False, "missing termination.tsv"
    raw = tsv.read_text(encoding="utf-8", errors="replace").strip()
    parts = raw.split("\t")
    if len(parts) < 2 or parts[0] != "psi":
        return raw, None, False, f"invalid termination record: {raw!r}"
    kind = parts[1]
    if kind == "return":
        return "return", 0, False, None
    if kind == "exit" and len(parts) >= 3:
        return "exit", int(parts[2], 10), False, None
    if kind == "crash":
        detail = parts[2] if len(parts) >= 3 else ""
        if detail == "Trap":
            return "crash Trap", None, True, None
        return f"crash {detail}".strip(), None, False, f"Psi crash: {detail}"
    detail = " ".join(parts[1:])
    return detail, None, False, f"Psi: {detail}"


def run_rust_psi(
    rust_cli: Path,
    project: SampleProject,
    target: str,
    rel_product: str,
    budget_args: list[str],
    tmp: Path,
    timeout: int,
    env: dict[str, str],
) -> dict:
    has_files = bool(project.output_files_decl)
    cwd = tmp / "rust_psi_run" if has_files else REPO
    entry_arg = str(REPO / rel_product) if has_files else rel_product
    if has_files:
        cwd.mkdir(parents=True, exist_ok=True)
    obs_dir = tmp / "rust_psi_obs"
    if obs_dir.exists():
        shutil.rmtree(obs_dir)
    run_args = filter_cli_args(project.cli_args, "run")
    code, out, err, to = run_cmd(
        [
            str(rust_cli),
            "run",
            "--target",
            target,
            "--outputs",
            str(obs_dir),
            *budget_args,
            *run_args,
            entry_arg,
        ],
        cwd=cwd,
        timeout=timeout,
        env=env,
        stdin_bytes=project.input_bytes,
    )
    if to:
        return {"error": "psi run timed out", "stage": "psi_run", "exit_code": None}
    if not (obs_dir / "termination.tsv").is_file():
        st, _, msg = parse_rust_diagnostic(decode_text(err), code, False, default_stage="psi_run")
        return {"error": msg, "stage": st, "exit_code": code}
    term, parsed_exit, is_trap, term_err = parse_rust_termination_tsv(obs_dir)
    if term_err is not None:
        return {"error": term_err, "stage": "psi_run", "exit_code": code}
    guest_out = (obs_dir / "stdout").read_bytes() if (obs_dir / "stdout").is_file() else b""
    guest_err = (obs_dir / "stderr").read_bytes() if (obs_dir / "stderr").is_file() else b""
    files = collect_output_files(cwd, project.output_files_decl) if has_files else None
    return {
        "error": None,
        "exit_code": parsed_exit,
        "trap": is_trap,
        "stdout": guest_out,
        "stderr": guest_err,
        "files": files,
    }


def run_omega_psi(
    omega_cli: Path,
    project: SampleProject,
    target: str,
    rel_product: str,
    budget_args: list[str],
    tmp: Path,
    timeout: int,
    env: dict[str, str],
) -> dict:
    has_files = bool(project.output_files_decl)
    cwd = tmp / "omega_psi_run" if has_files else REPO
    if has_files:
        cwd.mkdir(parents=True, exist_ok=True)
        setup_omega_run_dir(cwd)
    run_args = filter_cli_args(project.cli_args, "run")
    code, out, err, to = run_cmd(
        [str(omega_cli), "run", "--target", target, *budget_args, *run_args, rel_product],
        cwd=cwd,
        timeout=timeout,
        env=env,
        stdin_bytes=project.input_bytes,
    )
    if to:
        return {"error": "psi run timed out", "stage": "psi_run", "exit_code": None}
    if code is None:
        msg = decode_text(err).strip() or "failed to execute psi runner"
        return {"error": msg, "stage": "psi_run", "exit_code": None}
    err_text = decode_text(err)
    # source/ CLI emits `error: <cmd> <rel_product> ...` when run fails/faults.
    is_cli_err = code == 64
    if not is_cli_err:
        for line in err_text.splitlines():
            s = line.strip()
            m_comp = SOURCE_COMPILER_ERR_RE.match(s)
            if m_comp and m_comp.group("path") == rel_product:
                is_cli_err = True
                break
            m_simp = SOURCE_SIMPLE_ERR_RE.match(s)
            if (
                m_simp
                and m_simp.group("cmd") in {"run", "load", "io", "build", "dep", "pool", "path"}
                and m_simp.group("path") == rel_product
            ):
                is_cli_err = True
                break
    if is_cli_err:
        st, cd, msg = parse_source_diagnostic(err_text, code, False, default_stage="psi_run")
        return {"error": msg, "stage": st, "err_code": cd, "exit_code": code}
    if is_native_trap_exit(code) or code < 0:
        return {
            "error": f"psi runner crashed (exit {code})",
            "stage": "psi_run",
            "trap": True,
            "exit_code": code,
        }
    files = collect_output_files(cwd, project.output_files_decl) if has_files else None
    if code == 203:
        guest_err, _, _, is_trap = parse_rust_psi_stderr(err)
        if is_trap:
            return {
                "error": None,
                "exit_code": None,
                "trap": True,
                "stdout": out,
                "stderr": guest_err,
                "files": files,
            }
    return {
        "error": None,
        "exit_code": code,
        "trap": False,
        "stdout": out,
        "stderr": err,
        "files": files,
    }


def guest_run_env(project: SampleProject, base_env: dict[str, str]) -> dict[str, str]:
    env = base_env.copy()
    extra = f"{project.directory}{os.pathsep}{project.directory.parent}"
    env["PATH"] = extra + os.pathsep + env.get("PATH", "")
    return env


def run_rust_native(
    rust_cli: Path,
    project: SampleProject,
    target: str,
    rel_product: str,
    tmp: Path,
    timeout: int,
    env: dict[str, str],
    run_exe: bool,
) -> dict:
    bdir = tmp / "rust_nat_build"
    bdir.mkdir(parents=True, exist_ok=True)
    bld_args = filter_cli_args(project.cli_args, "build")
    code, out, err, to = run_cmd(
        [str(rust_cli), "build", "--target", target, "--build-dir", str(bdir), *bld_args, rel_product],
        cwd=REPO,
        timeout=timeout,
        env=env,
    )
    if to:
        return {"error": "native build timed out", "stage": "emit", "exit_code": None}
    if code != 0:
        st, _, msg = parse_rust_diagnostic(decode_text(err), code, False, default_stage="emit")
        if st == "check":
            st = "emit"
        return {"error": msg, "stage": st, "exit_code": code}
    exe = find_rust_published_exe(decode_text(out), bdir)
    if exe is None:
        return {"error": "published native executable not found", "stage": "emit", "exit_code": code}
    if not run_exe:
        return {"error": None, "exit_code": 0, "trap": False, "stdout": b"", "stderr": b"", "files": None}
    rdir = tmp / "rust_nat_run"
    rdir.mkdir(parents=True, exist_ok=True)
    rcode, rout, rerr, rto = run_cmd(
        [str(exe)], cwd=rdir, timeout=timeout, env=guest_run_env(project, env), stdin_bytes=project.input_bytes
    )
    if rto:
        return {"error": "native binary timed out", "stage": "native_run", "exit_code": None}
    if rcode is None:
        msg = decode_text(rerr).strip() or "failed to execute native binary"
        return {"error": msg, "stage": "native_run", "exit_code": None}
    norm_exit = normalize_win_exit(rcode)
    files = collect_output_files(rdir, project.output_files_decl) if project.output_files_decl else None
    return {
        "error": None,
        "exit_code": norm_exit,
        "trap": is_native_trap_exit(rcode),
        "stdout": rout,
        "stderr": rerr,
        "files": files,
    }


def run_omega_native(
    omega_cli: Path,
    project: SampleProject,
    target: str,
    rel_product: str,
    tmp: Path,
    timeout: int,
    env: dict[str, str],
    run_exe: bool,
) -> dict:
    bdir = tmp / "omega_nat_build"
    bdir.mkdir(parents=True, exist_ok=True)
    bld_args = filter_cli_args(project.cli_args, "build")
    code, out, err, to = run_cmd(
        [str(omega_cli), "build", "--target", target, "--build-dir", str(bdir), *bld_args, rel_product],
        cwd=REPO,
        timeout=timeout,
        env=env,
    )
    if to:
        return {"error": "native build timed out", "stage": "emit", "exit_code": None}
    if code != 0:
        st, cd, msg = parse_source_diagnostic(decode_text(err), code, False, default_stage="emit")
        if st == "check":
            st = "emit"
        return {"error": msg, "stage": st, "err_code": cd, "exit_code": code}
    exe = find_source_published_exe(bdir, target)
    if exe is None:
        return {"error": "published native executable not found", "stage": "emit", "exit_code": code}
    if not run_exe:
        return {"error": None, "exit_code": 0, "trap": False, "stdout": b"", "stderr": b"", "files": None}
    rdir = tmp / "omega_nat_run"
    rdir.mkdir(parents=True, exist_ok=True)
    rcode, rout, rerr, rto = run_cmd(
        [str(exe)], cwd=rdir, timeout=timeout, env=guest_run_env(project, env), stdin_bytes=project.input_bytes
    )
    if rto:
        return {"error": "native binary timed out", "stage": "native_run", "exit_code": None}
    if rcode is None:
        msg = decode_text(rerr).strip() or "failed to execute native binary"
        return {"error": msg, "stage": "native_run", "exit_code": None}
    norm_exit = normalize_win_exit(rcode)
    files = collect_output_files(rdir, project.output_files_decl) if project.output_files_decl else None
    return {
        "error": None,
        "exit_code": norm_exit,
        "trap": is_native_trap_exit(rcode),
        "stdout": rout,
        "stderr": rerr,
        "files": files,
    }


def compare_psi_runs(r_psi: dict, o_psi: dict, plumbing_notes: list[str]) -> str | None:
    if r_psi["stdout"] != o_psi["stdout"]:
        return f"psi stdout differs ({len(o_psi['stdout'])}B vs rust {len(r_psi['stdout'])}B)"
    if r_psi["stderr"] != o_psi["stderr"]:
        return f"psi stderr differs ({len(o_psi['stderr'])}B vs rust {len(r_psi['stderr'])}B)"
    if r_psi["files"] != o_psi["files"]:
        return "psi output_files differ from rust"
    re_code = r_psi["exit_code"]
    oe_code = o_psi["exit_code"]
    if re_code is not None and oe_code is not None:
        if not (0 <= re_code <= 255):
            if "exit_truncation_255" not in plumbing_notes:
                plumbing_notes.append("exit_truncation_255")
            if oe_code != (re_code & 255):
                return f"psi exit differs (source {oe_code} vs rust {re_code} & 255)"
        elif oe_code != re_code:
            return f"psi exit differs (source {oe_code} vs rust {re_code})"
    return None


def compare_native_and_psi(nat: dict, psi: dict, mask_psi_255: bool = False) -> str | None:
    if nat["stdout"] != psi["stdout"]:
        return f"native vs psi stdout differs ({len(nat['stdout'])}B vs {len(psi['stdout'])}B)"
    if nat["stderr"] != psi["stderr"]:
        return f"native vs psi stderr differs ({len(nat['stderr'])}B vs {len(psi['stderr'])}B)"
    if nat["files"] != psi["files"]:
        return "native vs psi output_files differ"
    if psi["trap"]:
        if not nat["trap"]:
            return f"native exit {nat['exit_code']} vs psi trap"
        return None
    ne = nat["exit_code"]
    pe = psi["exit_code"]
    if ne is not None and pe is not None:
        if mask_psi_255 and (ne & 255) == pe:
            return None
        if ne != pe:
            return f"native exit {ne} vs psi exit {pe}"
    return None


def compare_native_runs(r_nat: dict, o_nat: dict) -> str | None:
    if r_nat["stdout"] != o_nat["stdout"]:
        return f"native stdout differs from rust ({len(o_nat['stdout'])}B vs {len(r_nat['stdout'])}B)"
    if r_nat["stderr"] != o_nat["stderr"]:
        return f"native stderr differs from rust ({len(o_nat['stderr'])}B vs {len(r_nat['stderr'])}B)"
    if r_nat["files"] != o_nat["files"]:
        return "native output_files differ from rust"
    if r_nat["exit_code"] != o_nat["exit_code"]:
        return f"native exit differs (source {o_nat['exit_code']} vs rust {r_nat['exit_code']})"
    return None


def finalize_positive_verdict(base_res: dict, rust_only: bool = False) -> dict:
    r_ok = base_res["rust"]["status"] in {"pass", "checked", "no-oracle", "native-rejected"}
    if rust_only:
        if r_ok:
            base_res["parity_status"] = "rust_only_pass"
        else:
            base_res["parity_status"] = "rust_fail"
            st = base_res["rust"]["stage"] or "check"
            cd = base_res["rust"]["err_code"]
            msg = base_res["rust"]["detail"] or "rust failed"
            cid, norm = make_cluster_id(st, cd, msg)
            base_res.update(cluster_id=cid, cluster_stage=st, cluster_err_code=cd, cluster_norm_msg=norm)
        return base_res

    o_ok = base_res["omega"]["status"] in {
        "pass",
        "checked",
        "no-oracle",
        "native-rejected",
        "native_reject_exact",
        "native_reject_semantic",
    }
    if r_ok and o_ok:
        base_res["parity_status"] = (
            "reject_semantic" if base_res["omega"]["status"] == "native_reject_semantic" else "agree"
        )
    elif r_ok and not o_ok:
        base_res["parity_status"] = "omega_fail"
        st = base_res["omega"]["stage"] or "check"
        cd = base_res["omega"]["err_code"]
        msg = base_res["omega"]["detail"] or "failed"
        cid, norm = make_cluster_id(st, cd, msg)
        base_res.update(cluster_id=cid, cluster_stage=st, cluster_err_code=cd, cluster_norm_msg=norm)
    elif not r_ok and o_ok:
        base_res["parity_status"] = "rust_fail"
        st = base_res["rust"]["stage"] or "check"
        cd = base_res["rust"]["err_code"]
        msg = base_res["rust"]["detail"] or "rust failed"
        cid, norm = make_cluster_id(st, cd, msg)
        base_res.update(cluster_id=cid, cluster_stage=st, cluster_err_code=cd, cluster_norm_msg=norm)
    else:
        base_res["parity_status"] = "both_fail"
        st = base_res["omega"]["stage"] or base_res["rust"]["stage"] or "check"
        cd = base_res["omega"]["err_code"]
        msg = base_res["omega"]["detail"] or base_res["rust"]["detail"] or "both failed"
        cid, norm = make_cluster_id(st, cd, msg)
        base_res.update(cluster_id=cid, cluster_stage=st, cluster_err_code=cd, cluster_norm_msg=norm)
    return base_res


def compiler_sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def get_git_commit(repo: Path) -> str:
    res = subprocess.run(
        ["git", "rev-parse", "--short=12", "HEAD"],
        cwd=repo,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
    )
    return res.stdout.strip() if res.returncode == 0 else "unknown"


def build_report(
    results: list[dict],
    skipped_library: int,
    target: str,
    mode: str,
    rust_cli: Path,
    omega_cli: Path | None,
    filters: list[str],
    rust_only: bool = False,
) -> dict:
    total_discovered = len(results)
    not_host = sum(1 for r in results if r["parity_status"] == "not_host_runnable")
    executed = total_discovered - not_host

    rust_pass = sum(
        1
        for r in results
        if r["rust"]["status"] in {"pass", "checked", "no-oracle", "rejected", "native-rejected"}
    )
    omega_pass = sum(
        1
        for r in results
        if r["omega"]["status"]
        in {
            "pass",
            "checked",
            "no-oracle",
            "reject_exact",
            "reject_semantic",
            "native-rejected",
            "native_reject_exact",
            "native_reject_semantic",
        }
    )
    parity_agree = sum(
        1 for r in results if r["parity_status"] in {"agree", "reject_exact", "reject_semantic"}
    )
    rust_only_pass = sum(1 for r in results if r["parity_status"] == "rust_only_pass")
    omega_only_fail = sum(1 for r in results if r["parity_status"] == "omega_fail")
    rust_only_fail = sum(1 for r in results if r["parity_status"] == "rust_fail")
    both_fail = sum(1 for r in results if r["parity_status"] == "both_fail")

    inv_breakdown = Counter()
    rust_inv_breakdown = Counter()
    by_category: dict[str, dict[str, int]] = defaultdict(
        lambda: {"total": 0, "executed": 0, "rust_pass": 0, "parity_agree": 0, "oracle_agree": 0, "omega_fail": 0, "rust_fail": 0}
    )
    plumbing_counts = Counter()

    cluster_buckets: dict[str, dict] = {}
    total_failures = 0

    for r in results:
        cat = by_category[r["category"]]
        cat["total"] += 1
        if r["parity_status"] != "not_host_runnable":
            cat["executed"] += 1
        if r["rust"]["status"] in {"pass", "checked", "no-oracle", "rejected", "native-rejected"}:
            cat["rust_pass"] += 1
        if (r["parity_status"] in {"agree", "reject_exact"}
                and "no-oracle" not in (r["rust"]["status"], r["omega"]["status"])):
            cat["oracle_agree"] += 1
        if r["parity_status"] in {"agree", "reject_exact", "reject_semantic"}:
            cat["parity_agree"] += 1
        elif r["parity_status"] == "omega_fail":
            cat["omega_fail"] += 1
        elif r["parity_status"] == "rust_fail":
            cat["rust_fail"] += 1
        elif r["parity_status"] == "both_fail":
            cat["omega_fail"] += 1
            cat["rust_fail"] += 1

        if r["role"] == "intended-invalid":
            inv_breakdown[r["omega"]["status"]] += 1
            rust_inv_breakdown[r["rust"]["status"]] += 1

        for note in r["omega"].get("plumbing_notes", []):
            plumbing_counts[note] += 1

        cid = r.get("cluster_id")
        if cid is not None:
            total_failures += 1
            entry = cluster_buckets.get(cid)
            if entry is None:
                example_detail = (
                    r["rust"]["detail"] or r["omega"]["detail"]
                    if r["parity_status"] == "rust_fail"
                    else r["omega"]["detail"] or r["rust"]["detail"]
                )
                entry = {
                    "cluster_id": cid,
                    "stage": r["cluster_stage"],
                    "err_code": r["cluster_err_code"],
                    "normalized_message": r["cluster_norm_msg"],
                    "count": 0,
                    "categories": Counter(),
                    "roles": Counter(),
                    "example_sample": r["sample"],
                    "example_detail": example_detail,
                    "samples": [],
                }
                cluster_buckets[cid] = entry
            entry["count"] += 1
            entry["categories"][r["category"]] += 1
            entry["roles"][r["role"]] += 1
            entry["samples"].append(r["sample"])

    clusters_sorted = sorted(
        cluster_buckets.values(),
        key=lambda c: (-c["count"], STAGE_ORDER.get(c["stage"], 99), c["cluster_id"]),
    )
    clusters_out = []
    for idx, c in enumerate(clusters_sorted, 1):
        pct = round((100.0 * c["count"] / total_failures), 2) if total_failures else 0.0
        clusters_out.append(
            {
                "rank": idx,
                "cluster_id": c["cluster_id"],
                "stage": c["stage"],
                "err_code": c["err_code"],
                "normalized_message": c["normalized_message"],
                "count": c["count"],
                "pct_of_failures": pct,
                "categories": dict(sorted(c["categories"].items())),
                "roles": dict(sorted(c["roles"].items())),
                "example_sample": c["example_sample"],
                "example_detail": c["example_detail"],
                "samples": c["samples"],
            }
        )

    return {
        "schema_version": 1,
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "repo_commit": get_git_commit(REPO),
        "target": target,
        "mode": mode,
        "rust_only": rust_only,
        "rust_cli": str(rust_cli),
        "omega_cli": str(omega_cli) if omega_cli is not None else None,
        "filters": filters,
        "summary": {
            "total_discovered": total_discovered,
            "skipped_library": skipped_library,
            "executed": executed,
            "not_host_runnable": not_host,
            "rust_pass": rust_pass,
            "omega_pass": omega_pass,
            "parity_agree": parity_agree,
            "oracle_agree": sum(cat["oracle_agree"] for cat in by_category.values()),
            "rust_only_pass": rust_only_pass,
            "omega_only_fail": omega_only_fail,
            "rust_only_fail": rust_only_fail,
            "both_fail": both_fail,
            "intended_invalid_breakdown": {
                "reject_exact": inv_breakdown["reject_exact"],
                "reject_semantic": inv_breakdown["reject_semantic"],
                "false_accept": inv_breakdown["false_accept"],
                "capacity_or_loader_fail": inv_breakdown["capacity_or_loader_fail"],
                "usage_or_cli_gap": inv_breakdown["usage_or_cli_gap"],
                "crash": inv_breakdown["crash"],
                "fail": inv_breakdown["fail"],
            },
            "rust_intended_invalid_breakdown": dict(sorted(rust_inv_breakdown.items())),
            "plumbing_notes": dict(sorted(plumbing_counts.items())),
            "by_category": dict(sorted(by_category.items())),
        },
        "clusters": clusters_out,
        "samples": results,
    }


def render_markdown(report: dict, top_k: int) -> str:
    s = report["summary"]
    rust_only = bool(report.get("rust_only"))
    mode_label = f"{report['mode']}, rust-only" if rust_only else report["mode"]
    lines = [
        f"# `samples/spec/` Parity Scorecard (`{report['repo_commit']}` / `{report['target']}` / `{mode_label}`)",
        "",
        f"- Generated UTC: `{report['generated_at_utc']}`",
        f"- Rust CLI: `{report['rust_cli']}`",
        f"- Omega CLI: `{report['omega_cli'] or 'skipped (--rust-only)'}`",
        f"- Discovered: **{s['total_discovered']}** (skipped library: {s['skipped_library']}, not host runnable: {s['not_host_runnable']}, executed: **{s['executed']}**)",
        f"- Rust pass/reject OK: **{s['rust_pass']}** / {s['executed']}",
    ]
    if rust_only:
        lines.append(f"- Failures: `rust_only_fail={s['rust_only_fail']}`")
    else:
        lines.extend(
            [
                f"- Omega pass/reject OK: **{s['omega_pass']}** / {s['executed']}",
                f"- Both compilers matched the sample oracle: **{s['oracle_agree']}** / {s['executed']}",
                f"- Parity agree (incl. semantic rejections): **{s['parity_agree']}** / {s['executed']}",
                f"- Failures: `omega_only_fail={s['omega_only_fail']}`, `rust_only_fail={s['rust_only_fail']}`, `both_fail={s['both_fail']}`",
            ]
        )
    lines.extend(
        [
            "",
            "## Category Breakdown",
            "",
            "| Category | Total | Executed | Rust Pass | Parity Agree | Oracle Agree | Omega Fail | Rust Fail |",
            "|---|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for cat, stats in s["by_category"].items():
        lines.append(
            f"| `{cat}` | {stats['total']} | {stats['executed']} | {stats['rust_pass']} | {stats['parity_agree']} | {stats['oracle_agree']} | {stats['omega_fail']} | {stats['rust_fail']} |"
        )

    inv = s["rust_intended_invalid_breakdown"] if rust_only else s["intended_invalid_breakdown"]
    inv_title = "## Rust `intended-invalid` Breakdown" if rust_only else "## `intended-invalid` Breakdown"
    lines.extend(
        [
            "",
            inv_title,
            "",
            "| Outcome | Count |",
            "|---|---:|",
        ]
    )
    for k, v in inv.items():
        lines.append(f"| `{k}` | {v} |")

    lines.extend(
        [
            "",
            f"## Top {min(top_k, len(report['clusters']))} Failure Clusters (by sample yield)",
            "",
            "| Rank | Count | % Fail | Stage | Err | Normalized Diagnostic | Example Sample |",
            "|---:|---:|---:|---|---:|---|---|",
        ]
    )
    for c in report["clusters"][:top_k]:
        err_str = str(c["err_code"]) if c["err_code"] is not None else "-"
        diag = c["normalized_message"].replace("|", "\\|")
        lines.append(
            f"| {c['rank']} | {c['count']} | {c['pct_of_failures']}% | `{c['stage']}` | {err_str} | `{diag}` | `{c['example_sample']}` |"
        )

    lines.extend(["", "## Top Cluster Details", ""])
    for c in report["clusters"][: min(20, top_k)]:
        lines.append(f"### {c['rank']}. `{c['cluster_id']}` ({c['count']} samples)")
        lines.append(f"- Raw detail: `{c['example_detail']}`")
        for sample_path in c["samples"][:5]:
            lines.append(f"  - `{sample_path}`")
        lines.append("")

    false_accepts = [
        r["sample"] for r in report["samples"] if r["omega"]["status"] == "false_accept"
    ]
    lines.append(f"## False Accepts on `intended-invalid` ({len(false_accepts)})")
    lines.append("")
    if false_accepts:
        for sp in false_accepts[:50]:
            lines.append(f"- `{sp}`")
        if len(false_accepts) > 50:
            lines.append(f"- ... and {len(false_accepts) - 50} more")
    else:
        lines.append("None.")

    if s["plumbing_notes"]:
        lines.extend(["", "## Plumbing Notes", ""])
        for k, v in s["plumbing_notes"].items():
            lines.append(f"- `{k}`: {v} sample(s)")

    return "\n".join(lines) + "\n"


def split_csv_args(values: list[str]) -> list[str]:
    out: list[str] = []
    for val in values:
        for part in val.split(","):
            s = part.strip()
            if s:
                out.append(s)
    return out


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rust", type=Path, help="Path to Rust-built omega CLI executable")
    parser.add_argument(
        "omega",
        type=Path,
        nargs="?",
        help="Path to source/-built omega CLI executable (optional with --build-omega)",
    )
    parser.add_argument(
        "--build-omega",
        action="store_true",
        help="Build source/application/build.omg using the Rust CLI into a temporary build dir",
    )
    parser.add_argument(
        "--build-timeout",
        type=int,
        metavar="SECONDS",
        help="Time limit for constructing the compiler with --build-omega (default: wait for the build)",
    )
    parser.add_argument(
        "--rust-only",
        action="store_true",
        help="Run only the Rust CLI baseline across samples/spec/ without requiring a source/ omega binary",
    )
    parser.add_argument(
        "--target",
        default=detect_host_target(),
        help="Target triple name (default: auto-detected host target)",
    )
    parser.add_argument(
        "--mode",
        choices=("check", "psi", "full"),
        default="full",
        help="Execution parity depth (default: full)",
    )
    parser.add_argument(
        "--filter",
        action="append",
        default=[],
        help="Filter samples by path substring (repeatable and comma-separated)",
    )
    parser.add_argument(
        "--exact",
        action="store_true",
        help="Require exact relative-path matches in --filter",
    )
    parser.add_argument(
        "--regex",
        action="append",
        default=[],
        help="Filter samples by regex matching relative path (repeatable)",
    )
    parser.add_argument(
        "--category",
        action="append",
        default=[],
        help="Filter top-level samples/spec/ category (repeatable and comma-separated)",
    )
    parser.add_argument(
        "--role",
        action="append",
        default=[],
        help="Filter sample role (intended-invalid, check-only, library, program, example)",
    )
    parser.add_argument(
        "--track",
        action="append",
        choices=("A", "B", "C", "D"),
        default=[],
        help="Apply curated filter preset for Track A, B, C, or D",
    )
    parser.add_argument(
        "--cross-check",
        action="store_true",
        help="Run --check against first bound target on non-host-runnable samples",
    )
    parser.add_argument(
        "--include-library",
        action="store_true",
        help="Include role=='library' samples instead of skipping them like sample-gate",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=min(os.cpu_count() or 4, 8),
        help="Worker threads for parallel sample execution",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=60,
        help="Per-sample compiler invocation timeout in seconds (default: 60)",
    )
    parser.add_argument(
        "--top",
        type=int,
        default=25,
        help="Number of top failure clusters to display (default: 25)",
    )
    parser.add_argument(
        "--json-out",
        "--out",
        dest="json_out",
        type=Path,
        help="Write structured JSON parity report to path",
    )
    parser.add_argument(
        "--md-out",
        type=Path,
        help="Write Markdown parity scorecard to path",
    )
    parser.add_argument(
        "--fail-on-diff",
        action="store_true",
        help="Exit non-zero if any parity failures exist",
    )
    args = parser.parse_args()
    if args.build_timeout is not None and args.build_timeout <= 0:
        parser.error("--build-timeout must be positive")

    try:
        rust_cli = args.rust.resolve(strict=True)
    except OSError as exc:
        parser.error(f"invalid rust CLI path {args.rust}: {exc}")
    if args.omega is None and not args.build_omega and not args.rust_only:
        parser.error("positional `omega` path is required unless --build-omega or --rust-only is set")

    filters = split_csv_args(args.filter)
    for tr in args.track:
        filters.extend(TRACK_FILTERS[tr])
    categories = split_csv_args(args.category)
    roles = split_csv_args(args.role)
    include_library = args.include_library or ("library" in roles)

    try:
        projects, skipped_library = discover_spec_samples(
            SPEC_ROOT,
            REPO,
            filters=filters,
            exact=args.exact,
            regexes=args.regex,
            categories=categories,
            roles=roles,
            include_library=include_library,
        )
    except (ValueError, re.error) as exc:
        parser.error(str(exc))

    temp_omega_ctx = None
    try:
        if args.rust_only:
            omega_cli = None
        elif args.omega is not None:
            try:
                omega_cli = args.omega.resolve(strict=True)
            except OSError as exc:
                parser.error(f"invalid omega CLI path {args.omega}: {exc}")
        else:
            temp_omega_ctx = tempfile.TemporaryDirectory(prefix="omega_cli_build_")
            try:
                omega_cli = build_omega_cli(rust_cli, Path(temp_omega_ctx.name), args.build_timeout)
            except RuntimeError as exc:
                print(f"error: {exc}", file=sys.stderr)
                return 2

        rust_hash = compiler_sha256(rust_cli)
        omega_hash = compiler_sha256(omega_cli) if omega_cli is not None else None
        t0 = time.monotonic()
        results_by_idx: list[dict | None] = [None] * len(projects)
        workers = max(1, args.jobs)
        if workers == 1:
            for idx, proj in enumerate(projects):
                results_by_idx[idx] = evaluate_sample(
                    proj,
                    rust_cli,
                    omega_cli,
                    args.target,
                    args.mode,
                    args.cross_check,
                    args.timeout,
                    rust_only=args.rust_only,
                )
        else:
            with ThreadPoolExecutor(max_workers=workers) as pool:
                fut_map = {
                    pool.submit(
                        evaluate_sample,
                        proj,
                        rust_cli,
                        omega_cli,
                        args.target,
                        args.mode,
                        args.cross_check,
                        args.timeout,
                        args.rust_only,
                    ): idx
                    for idx, proj in enumerate(projects)
                }
                for fut in as_completed(fut_map):
                    idx = fut_map[fut]
                    results_by_idx[idx] = fut.result()

        elapsed = time.monotonic() - t0
        results = [r for r in results_by_idx if r is not None]
        report = build_report(
            results,
            skipped_library=skipped_library,
            target=args.target,
            mode=args.mode,
            rust_cli=rust_cli,
            omega_cli=omega_cli,
            filters=filters,
            rust_only=args.rust_only,
        )

        report["rust_cli_sha256"] = rust_hash
        report["omega_cli_sha256"] = omega_hash
        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        if args.md_out:
            args.md_out.parent.mkdir(parents=True, exist_ok=True)
            args.md_out.write_text(render_markdown(report, args.top), encoding="utf-8")

        s = report["summary"]
        print(
            f"spec_parity ({report['repo_commit']}, {args.target}, mode={args.mode}, rust_only={args.rust_only}, {elapsed:.1f}s): "
            f"discovered={s['total_discovered']} executed={s['executed']} "
            f"rust_ok={s['rust_pass']} omega_ok={s['omega_pass']} "
            f"agree={s['parity_agree']} oracle_agree={s['oracle_agree']} omega_fail={s['omega_only_fail']} "
            f"rust_fail={s['rust_only_fail']} both_fail={s['both_fail']}"
        )
        inv = s["rust_intended_invalid_breakdown"] if args.rust_only else s["intended_invalid_breakdown"]
        print(
            "intended-invalid: "
            + ", ".join(f"{k}={v}" for k, v in inv.items())
        )
        if report["clusters"]:
            print(f"\nTop {min(args.top, len(report['clusters']))} failure clusters by sample yield:")
            print(f"{'Rank':>4}  {'Count':>5}  {'Stage':<10}  {'Err':>4}  {'Normalized Diagnostic':<60}  Example")
            for c in report["clusters"][: args.top]:
                err_s = str(c["err_code"]) if c["err_code"] is not None else "-"
                msg = c["normalized_message"][:60]
                print(
                    f"{c['rank']:>4}  {c['count']:>5}  {c['stage']:<10}  {err_s:>4}  {msg:<60}  {c['example_sample']}"
                )

        if args.fail_on_diff:
            if args.rust_only and s["rust_only_fail"] > 0:
                return 1
            if not args.rust_only and (
                s["omega_only_fail"] > 0 or s["rust_only_fail"] > 0 or s["both_fail"] > 0
            ):
                return 1
        return 0
    finally:
        if temp_omega_ctx is not None:
            temp_omega_ctx.cleanup()


if __name__ == "__main__":
    sys.exit(main())
