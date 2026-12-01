#!/usr/bin/env python3
"""Check OCREQ V1 framing, staging, package keys, ordering, graph, snapshots,
subject commitment, and artifact emission of a built Omega request application."""
from __future__ import annotations
from pathlib import Path
import argparse
import hashlib
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tests/bootstrap"))
from conformance.vectors import ocreq_lineage_cases, ocreq_request

OCOUT_HEADER = b"\xffOCOUT\x01\x00"


def u32(value: int) -> bytes:
    return struct.pack("<I", value)


def field(payload: bytes) -> bytes:
    return u32(len(payload)) + payload


def hash_field(payload: bytes) -> bytes:
    return struct.pack(">Q", len(payload)) + payload


def workspace_lineage(ws_label: bytes, member: bytes) -> bytes:
    ws_digest = hashlib.sha256(ws_label).digest()
    return field(b"\x03" + ws_digest + field(member))


def workspace_pkg_key(name: bytes, ws_label: bytes, member: bytes) -> bytes:
    ws_digest = hashlib.sha256(ws_label).digest()
    h = hashlib.sha256()
    h.update(hash_field(b"omega-package-key-identity-v1"))
    h.update(hash_field(name))
    h.update(hash_field(b"workspace"))
    h.update(hash_field(ws_digest))
    h.update(hash_field(member))
    return h.digest()


def snap_dir(path: bytes) -> bytes:
    return u32(1) + field(path)


def snap_file(path: bytes, content: bytes, executable: int = 0) -> bytes:
    return u32(2) + field(path) + u32(executable) + field(content)


def build_package_row(name: bytes, lineage: bytes, role: int, snaps: list[bytes]) -> bytes:
    return (
        field(name)
        + lineage
        + field(b"")  # revision
        + field(b"")  # tree
        + field(b"")  # content
        + field(b"")  # member projection
        + u32(role)
        + u32(len(snaps))
        + b"".join(snaps)
    )


def build_edge_row(requester: int, scope: int, alias: bytes, target: int) -> bytes:
    return u32(requester) + u32(scope) + field(alias) + u32(target)


def build_ocreq(
    packages: list[bytes],
    edges: list[bytes],
    root_pkg: int,
    root_role: int,
    *,
    product: int = 2,
    target_profile: bytes = b"macos_arm64",
    corrupt_commitment: bool = False,
) -> bytes:
    subject = (
        u32(len(packages))
        + b"".join(packages)
        + u32(len(edges))
        + b"".join(edges)
        + u32(root_pkg)
        + u32(root_role)
    )
    commitment = hashlib.sha256(b"omega.ocreq.subject.sha256.v1\x00" + subject).digest()
    if corrupt_commitment:
        commitment = bytes([commitment[0] ^ 0xFF]) + commitment[1:]
    invocation = u32(product) + field(target_profile) + u32(0) + commitment
    return b"OCREQ\x01\x00\x00" + u32(len(subject)) + u32(len(invocation)) + subject + invocation


def run_request(program: Path, request: bytes) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run([program], input=request, capture_output=True)


def check_exact(program: Path, request: bytes, expected: bytes, label: str = "") -> None:
    result = run_request(program, request)
    assert result.returncode == expected[8], (label, len(request), result.returncode, expected[8], result.stderr)
    assert result.stdout == expected, (label, len(request), result.stdout, expected)


def check_reject(program: Path, request: bytes, label: str, expected_code: int | None = None) -> None:
    result = run_request(program, request)
    assert result.returncode == 1, (label, result.returncode, result.stdout[:32], result.stderr)
    assert result.stdout.startswith(OCOUT_HEADER), (label, result.stdout[:16])
    assert result.stdout[8] == 1, (label, result.stdout[8])
    assert len(result.stdout) in (40, 48), (label, len(result.stdout))
    if expected_code is not None:
        code = struct.unpack_from("<I", result.stdout, 12)[0]
        assert code == expected_code, (label, code, expected_code)


def check_complete_psi(program: Path, request: bytes, label: str) -> bytes:
    result = run_request(program, request)
    assert result.returncode == 0, (label, result.returncode, result.stdout[:40], result.stderr)
    assert result.stdout.startswith(b"PSITERM\x00"), (label, result.stdout[:16])
    assert len(result.stdout) >= 12, (label, len(result.stdout))
    fmt, vocab = struct.unpack_from("<HH", result.stdout, 8)
    assert fmt == 315 and vocab == 143, (label, fmt, vocab)
    return result.stdout


def main() -> None:
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("program", type=Path)
    program = args.parse_args().program.resolve()

    # 1. Preserve original staging & lineage wire conformance checks (provision 25 vs 26).
    name = b"main.omg"
    capacity = 65536
    size = capacity - len(ocreq_request(b"", name))
    filled = ocreq_request(b"\xff" * size, name)
    assert len(filled) == capacity

    for label, request, bad_offset in ocreq_lineage_cases():
        expected = (
            (2, 0, 0, 25, 0, 0, 0)
            if bad_offset is None
            else (1, 1, 0, 1, bad_offset, 0, 0)
        )
        check_exact(program, request, OCOUT_HEADER + struct.pack("<BBHIQQQ", *expected), label=label)

    check_exact(program, filled, OCOUT_HEADER + struct.pack("<BBHIQQQ", 2, 0, 0, 25, 0, 0, 0), label="filled-65536")
    check_exact(
        program,
        filled + b"\xff",
        OCOUT_HEADER + struct.pack("<BBHIQQQ", 2, 1, 0, 26, capacity, capacity, capacity + 1),
        label="over-budget-65537",
    )

    # 2. Successful single-package Terminal Psi artifact request & check request.
    src_ok = b"machine main() -> u8 { 40 + 2 }"
    app_lin = workspace_lineage(b"ocreq-app-ws", b"app")
    app_pkg = build_package_row(b"app", app_lin, 2, [snap_file(b"main.omg", src_ok)])

    req_psi = build_ocreq([app_pkg], [], 0, 2, product=2)
    psi_bytes = check_complete_psi(program, req_psi, "single-terminal-artifact")
    assert len(psi_bytes) > 12

    req_check = build_ocreq([app_pkg], [], 0, 2, product=1)
    res_check = run_request(program, req_check)
    assert res_check.returncode == 0 and res_check.stdout == b"", (res_check.returncode, res_check.stdout)

    # 3. Successful multi-package DAG (strictly ordered by recomputed PackageKeyIdentity,
    #    canonical edges, nested directory + regular file with parent closure).
    lib_lin = workspace_lineage(b"ocreq-app-ws", b"lib")
    lib_pkg = build_package_row(
        b"lib",
        lib_lin,
        1,
        [snap_dir(b"src"), snap_file(b"src/helper.omg", b"public machine one() -> u8 { 1 }")],
    )
    k_app = workspace_pkg_key(b"app", b"ocreq-app-ws", b"app")
    k_lib = workspace_pkg_key(b"lib", b"ocreq-app-ws", b"lib")
    assert k_app != k_lib
    if k_app < k_lib:
        ordered_pkgs = [app_pkg, lib_pkg]
        root_idx, lib_idx = 0, 1
    else:
        ordered_pkgs = [lib_pkg, app_pkg]
        root_idx, lib_idx = 1, 0

    req_dag = build_ocreq(
        ordered_pkgs,
        [build_edge_row(root_idx, 1, b"lib", lib_idx)],
        root_idx,
        2,
        product=2,
    )
    check_complete_psi(program, req_dag, "multi-package-dag-artifact")

    # 3b. Spec-pinned GitHub & Git-SSH PackageKeyIdentity vectors
    #     (`wiki/spec/build/compiler_request.md#shared-package-identity`):
    #     ssh://git@git.example:2222/org/pkg -> 1611dce5... < b920e334... (https://github.com/example/pkg)
    gh_lin = field(b"\x00" + field(b"example") + field(b"pkg"))
    ssh_lin = field(b"\x02\x01\x01" + field(b"git") + field(b"git.example") + b"\x01" + struct.pack("<H", 2222) + field(b"org/pkg"))
    ssh_pkg = build_package_row(b"program", ssh_lin, 2, [snap_file(b"main.omg", src_ok)])
    gh_pkg = build_package_row(b"program", gh_lin, 1, [snap_file(b"lib.omg", b"public machine one() -> u8 { 1 }")])
    check_complete_psi(
        program,
        build_ocreq([ssh_pkg, gh_pkg], [build_edge_row(0, 1, b"dep", 1)], 0, 2, product=2),
        "spec-vectors-canonical-order",
    )
    check_reject(
        program,
        build_ocreq([gh_pkg, ssh_pkg], [build_edge_row(1, 1, b"dep", 0)], 1, 2, product=2),
        "spec-vectors-reversed-order",
        expected_code=1,
    )

    # 4. Negative twins for Phases 3, 4, 5, 8, and 9-11.
    # Phase 3: duplicate package key
    check_reject(
        program,
        build_ocreq([app_pkg, app_pkg], [build_edge_row(0, 1, b"dup", 1)], 0, 2, product=2),
        "phase3-duplicate-pkg-key",
        expected_code=1,
    )
    # Phase 3: out-of-order package keys (reverse of canonical order)
    rev_root = 1 - root_idx
    rev_lib = 1 - lib_idx
    check_reject(
        program,
        build_ocreq(
            list(reversed(ordered_pkgs)),
            [build_edge_row(rev_root, 1, b"lib", rev_lib)],
            rev_root,
            2,
            product=2,
        ),
        "phase3-unordered-pkg-keys",
        expected_code=1,
    )
    # Phase 4: root role mismatch (root package is application=2, request claims package=1)
    check_reject(
        program,
        build_ocreq([app_pkg], [], 0, 1, product=2),
        "phase4-root-role-mismatch",
        expected_code=1,
    )
    # Phase 4: dangling edge target
    check_reject(
        program,
        build_ocreq([app_pkg], [build_edge_row(0, 1, b"missing", 5)], 0, 2, product=2),
        "phase4-dangling-edge-target",
        expected_code=1,
    )
    # Phase 4: cyclic dependency graph (root -> lib -> root)
    edge_a = build_edge_row(root_idx, 1, b"lib", lib_idx)
    edge_b = build_edge_row(lib_idx, 1, b"app", root_idx)
    cyc_edges = [edge_a, edge_b] if root_idx < lib_idx else [edge_b, edge_a]
    check_reject(
        program,
        build_ocreq(ordered_pkgs, cyc_edges, root_idx, 2, product=2),
        "phase4-cyclic-graph",
        expected_code=1,
    )
    # Phase 4: unreachable package (no edge from root to lib)
    check_reject(
        program,
        build_ocreq(ordered_pkgs, [], root_idx, 2, product=2),
        "phase4-unreachable-package",
        expected_code=1,
    )
    # Phase 4: non-canonical edge ordering (alias "z" before "a")
    check_reject(
        program,
        build_ocreq(
            ordered_pkgs,
            [build_edge_row(root_idx, 1, b"z_dep", lib_idx), build_edge_row(root_idx, 1, b"a_dep", lib_idx)],
            root_idx,
            2,
            product=2,
        ),
        "phase4-unordered-edges",
        expected_code=1,
    )
    # Phase 5: out-of-order snapshot paths
    bad_snap_order = build_package_row(
        b"app",
        app_lin,
        2,
        [snap_file(b"z.omg", src_ok), snap_file(b"a.omg", src_ok)],
    )
    check_reject(
        program,
        build_ocreq([bad_snap_order], [], 0, 2, product=2),
        "phase5-unordered-snapshot-paths",
        expected_code=1,
    )
    # Phase 5: missing parent directory in snapshot
    bad_snap_parent = build_package_row(
        b"app",
        app_lin,
        2,
        [snap_file(b"nested/main.omg", src_ok)],
    )
    check_reject(
        program,
        build_ocreq([bad_snap_parent], [], 0, 2, product=2),
        "phase5-missing-parent-dir",
        expected_code=1,
    )
    # Phase 8: corrupted subject commitment
    check_reject(
        program,
        build_ocreq([app_pkg], [], 0, 2, product=2, corrupt_commitment=True),
        "phase8-bad-commitment",
        expected_code=1,
    )
    # Phase 9-11: invalid Omega source -> Reject, never an artifact prefix
    bad_src_pkg = build_package_row(b"app", app_lin, 2, [snap_file(b"main.omg", b"machine main( -> {")])
    check_reject(
        program,
        build_ocreq([bad_src_pkg], [], 0, 2, product=2),
        "phase10-invalid-source",
    )

    print("PASS: OCREQ V1 staging, package keys, ordering, graph, snapshots, commitment, and artifact tests")


if __name__ == "__main__":
    main()
