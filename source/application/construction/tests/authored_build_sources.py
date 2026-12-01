#!/usr/bin/env python3
"""Verify closed source-set authored Build validation in the hosted construction
application across native and Psi execution with exact agreement."""
from __future__ import annotations

import argparse
import csv
import struct
import subprocess
import tempfile
from pathlib import Path


STATUS_OK = 0
STATUS_CAPACITY = 252
STATUS_MALFORMED = 253


def encode_packet(
    packages: list[tuple[str, int]],
    edges: list[tuple[int, int, str]],
    units: list[tuple[int, str, bytes]],
    entry_unit: int,
    entry_name: str,
    *,
    build_sources: list[tuple[int, str, bytes]] | None = None,
    build_entries: list[tuple[int, int]] | None = None,
    buffer_length_override: int | None = None,
) -> bytes:
    """Encode a closed source-set v1 or v2 packet."""
    buf = bytearray()

    def put_bytes(data: bytes) -> tuple[int, int]:
        start = len(buf)
        buf.extend(data)
        return start, len(buf)

    entry_start, entry_end = put_bytes(entry_name.encode("utf-8"))

    pkg_rows: list[int] = []
    for name, role in packages:
        ns, ne = put_bytes(name.encode("utf-8"))
        pkg_rows.extend((ns, ne, role))

    edge_rows: list[int] = []
    for req, tgt, alias in edges:
        as_, ae = put_bytes(alias.encode("utf-8"))
        edge_rows.extend((req, tgt, as_, ae))

    unit_rows: list[int] = []
    for owner, path, src in units:
        ss, se = put_bytes(src)
        ps, pe = put_bytes(path.encode("utf-8"))
        unit_rows.extend((owner, ss, se, ps, pe))

    build_entry_rows: list[int] = []
    build_file_rows: list[int] = []
    version = 1
    if build_sources is not None:
        version = 2
        assert build_entries is not None
        for req_ord, build_ord in build_entries:
            build_entry_rows.extend((req_ord, build_ord))
        for supplier, path, src in build_sources:
            ss, se = put_bytes(src)
            ps, pe = put_bytes(path.encode("utf-8"))
            build_file_rows.extend((supplier, ss, se, ps, pe))

    buf_len = len(buf) if buffer_length_override is None else buffer_length_override
    header = [
        0,
        version,
        len(packages),
        len(edges),
        len(units),
        entry_unit,
        entry_start,
        entry_end,
        buf_len,
    ]
    if version == 2:
        header.append(len(build_sources))

    words = header + pkg_rows + edge_rows + unit_rows + build_entry_rows + build_file_rows
    return struct.pack(f"<{len(words)}I", *words) + bytes(buf)


def build_cases() -> dict[str, tuple[bytes, int]]:
    """Construct focused positive and negative twins for authored Build sources."""
    cases: dict[str, tuple[bytes, int]] = {}

    # 1. Positive: two packages each selecting their own root build.omg, plus a
    #    nested helper Build file in package 0.
    valid_authored = encode_packet(
        packages=[("app", 0), ("lib", 0)],
        edges=[(0, 1, "lib")],
        units=[(0, "main.omg", b"machine entry() {}"), (1, "lib.omg", b"public machine f() {}")],
        entry_unit=0,
        entry_name="entry",
        build_sources=[
            (0, "build.omg", b"machine build() {}"),
            (0, "tools/gen.omg", b"public machine gen() {}"),
            (1, "build.omg", b"machine build() {}"),
        ],
        build_entries=[(0, 0), (1, 2)],
    )
    cases["valid_authored_build"] = (valid_authored, STATUS_OK)

    # 2. Positive: package 0 lacks build.omg and selects defaults/build.omg from
    #    the unique core package (role 1).
    cases["valid_core_default_fallback"] = (
        encode_packet(
            packages=[("app", 0), ("core", 1)],
            edges=[],
            units=[(0, "main.omg", b"machine entry() {}")],
            entry_unit=0,
            entry_name="entry",
            build_sources=[
                (1, "build.omg", b"machine build() {}"),
                (1, "defaults/build.omg", b"machine build() {}"),
            ],
            build_entries=[(0, 1), (1, 0)],
        ),
        STATUS_OK,
    )

    # 3. Positive: version-1 closed source set without Build tables.
    cases["valid_v1_no_build_sources"] = (
        encode_packet(
            packages=[("app", 0)],
            edges=[],
            units=[(0, "main.omg", b"machine entry() {}")],
            entry_unit=0,
            entry_name="entry",
        ),
        STATUS_OK,
    )

    # 4. Negative twin: package 0 selects a Build row owned by package 1.
    cases["reject_foreign_build_owner"] = (
        encode_packet(
            packages=[("app", 0), ("other", 0)],
            edges=[],
            units=[(0, "main.omg", b"machine entry() {}")],
            entry_unit=0,
            entry_name="entry",
            build_sources=[
                (0, "build.omg", b"machine build() {}"),
                (1, "build.omg", b"machine build() {}"),
            ],
            build_entries=[(0, 1), (1, 1)],
        ),
        STATUS_MALFORMED,
    )

    # 5. Negative: package 0 selects its own nested sub/build.omg instead of root build.omg.
    cases["reject_nested_build_path_selection"] = (
        encode_packet(
            packages=[("app", 0)],
            edges=[],
            units=[(0, "main.omg", b"machine entry() {}")],
            entry_unit=0,
            entry_name="entry",
            build_sources=[(0, "sub/build.omg", b"machine build() {}")],
            build_entries=[(0, 0)],
        ),
        STATUS_MALFORMED,
    )

    # 6. Negative: package 0 selects a non-build.omg filename it owns.
    cases["reject_non_build_filename_selection"] = (
        encode_packet(
            packages=[("app", 0)],
            edges=[],
            units=[(0, "main.omg", b"machine entry() {}")],
            entry_unit=0,
            entry_name="entry",
            build_sources=[(0, "helper.omg", b"machine build() {}")],
            build_entries=[(0, 0)],
        ),
        STATUS_MALFORMED,
    )

    # 7. Negative: package 0 has its own build.omg but selects core's defaults/build.omg.
    cases["reject_default_when_local_build_exists"] = (
        encode_packet(
            packages=[("app", 0), ("core", 1)],
            edges=[],
            units=[(0, "main.omg", b"machine entry() {}")],
            entry_unit=0,
            entry_name="entry",
            build_sources=[
                (0, "build.omg", b"machine build() {}"),
                (1, "build.omg", b"machine build() {}"),
                (1, "defaults/build.omg", b"machine build() {}"),
            ],
            build_entries=[(0, 2), (1, 1)],
        ),
        STATUS_MALFORMED,
    )

    # 8. Negative: package 0 selects defaults/build.omg from an ordinary (non-core) package.
    cases["reject_default_from_non_core"] = (
        encode_packet(
            packages=[("app", 0), ("helper", 0)],
            edges=[],
            units=[(0, "main.omg", b"machine entry() {}")],
            entry_unit=0,
            entry_name="entry",
            build_sources=[
                (1, "build.omg", b"machine build() {}"),
                (1, "defaults/build.omg", b"machine build() {}"),
            ],
            build_entries=[(0, 1), (1, 0)],
        ),
        STATUS_MALFORMED,
    )

    # 9. Negative: two core packages (role 1) break unique-core fallback.
    cases["reject_default_with_duplicate_core"] = (
        encode_packet(
            packages=[("app", 0), ("core_a", 1), ("core_b", 1)],
            edges=[],
            units=[(0, "main.omg", b"machine entry() {}")],
            entry_unit=0,
            entry_name="entry",
            build_sources=[
                (1, "build.omg", b"machine build() {}"),
                (1, "defaults/build.omg", b"machine build() {}"),
                (2, "build.omg", b"machine build() {}"),
            ],
            build_entries=[(0, 1), (1, 0), (2, 2)],
        ),
        STATUS_MALFORMED,
    )

    # 10. Negative: duplicate (supplier, path) pair in Build file table.
    cases["reject_duplicate_build_file_path"] = (
        encode_packet(
            packages=[("app", 0)],
            edges=[],
            units=[(0, "main.omg", b"machine entry() {}")],
            entry_unit=0,
            entry_name="entry",
            build_sources=[
                (0, "build.omg", b"machine build() {}"),
                (0, "build.omg", b"machine build() {}"),
            ],
            build_entries=[(0, 0)],
        ),
        STATUS_MALFORMED,
    )

    # 11. Negative: parent directory traversal in Build file path.
    cases["reject_parent_traversal_build_path"] = (
        encode_packet(
            packages=[("app", 0)],
            edges=[],
            units=[(0, "main.omg", b"machine entry() {}")],
            entry_unit=0,
            entry_name="entry",
            build_sources=[
                (0, "build.omg", b"machine build() {}"),
                (0, "../escape.omg", b"machine f() {}"),
            ],
            build_entries=[(0, 0)],
        ),
        STATUS_MALFORMED,
    )

    # 12. Negative: leading slash in Build file path.
    cases["reject_leading_slash_build_path"] = (
        encode_packet(
            packages=[("app", 0)],
            edges=[],
            units=[(0, "main.omg", b"machine entry() {}")],
            entry_unit=0,
            entry_name="entry",
            build_sources=[
                (0, "build.omg", b"machine build() {}"),
                (0, "/abs.omg", b"machine f() {}"),
            ],
            build_entries=[(0, 0)],
        ),
        STATUS_MALFORMED,
    )

    # 13. Negative: backslash in Build file path.
    cases["reject_backslash_build_path"] = (
        encode_packet(
            packages=[("app", 0)],
            edges=[],
            units=[(0, "main.omg", b"machine entry() {}")],
            entry_unit=0,
            entry_name="entry",
            build_sources=[
                (0, "build.omg", b"machine build() {}"),
                (0, "sub\\helper.omg", b"machine f() {}"),
            ],
            build_entries=[(0, 0)],
        ),
        STATUS_MALFORMED,
    )

    # 14. Negative: out-of-order requester rows in Selected Build table.
    cases["reject_out_of_order_requester"] = (
        encode_packet(
            packages=[("app", 0), ("lib", 0)],
            edges=[],
            units=[(0, "main.omg", b"machine entry() {}")],
            entry_unit=0,
            entry_name="entry",
            build_sources=[
                (0, "build.omg", b"machine build() {}"),
                (1, "build.omg", b"machine build() {}"),
            ],
            build_entries=[(1, 1), (0, 0)],
        ),
        STATUS_MALFORMED,
    )

    # 15. Negative: trailing byte after declared buffer length.
    cases["reject_trailing_bytes"] = (valid_authored + b"\x00", STATUS_MALFORMED)

    # 16. Negative: declared buffer length exceeds 128 KiB staging capacity.
    cases["reject_over_capacity_buffer"] = (
        encode_packet(
            packages=[("app", 0)],
            edges=[],
            units=[(0, "main.omg", b"machine entry() {}")],
            entry_unit=0,
            entry_name="entry",
            build_sources=[(0, "build.omg", b"machine build() {}")],
            build_entries=[(0, 0)],
            buffer_length_override=131073,
        ),
        STATUS_CAPACITY,
    )

    return cases


def run_psi_batch(
    omega: Path,
    project_build: Path,
    inputs_dir: Path,
    outputs_dir: Path,
    expected: dict[str, int],
) -> tuple[dict[str, bytes], dict[str, bytes]]:
    subprocess.run(
        [
            str(omega),
            "run",
            "--psi-work-budget",
            "5000000",
            "--inputs",
            str(inputs_dir),
            "--outputs",
            str(outputs_dir),
            str(project_build),
        ],
        stdin=subprocess.DEVNULL,
        check=True,
    )
    with (outputs_dir / "results.tsv").open(newline="") as report:
        rows = list(csv.DictReader(report, delimiter="\t"))
    observed_names = [row["case"] for row in rows]
    assert observed_names == sorted(expected), (observed_names, sorted(expected))

    stdout_by_case: dict[str, bytes] = {}
    stderr_by_case: dict[str, bytes] = {}
    for row in rows:
        name = row["case"]
        status = str(expected[name])
        assert (row["termination"], row["detail"]) == ("exit", status), (
            f"Psi case {name}: expected exit {status}, got {row}"
        )
        stdout_bytes = (outputs_dir / f"{name}.stdout").read_bytes()
        if expected[name] == STATUS_OK:
            assert len(stdout_bytes) > 0, f"Psi case {name} emitted empty tape"
        else:
            assert stdout_bytes == b"", f"Psi case {name} emitted {len(stdout_bytes)} stdout bytes"
        stdout_by_case[name] = stdout_bytes
        stderr_by_case[name] = (outputs_dir / f"{name}.stderr").read_bytes()
    return stdout_by_case, stderr_by_case


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--omega", type=Path, required=True, help="path to omega compiler binary")
    parser.add_argument("--binary", type=Path, required=True, help="path to built native construction binary")
    parser.add_argument(
        "--project-build",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "build.omg",
        help="path to construction build.omg",
    )
    args = parser.parse_args()

    omega = args.omega.resolve()
    binary = args.binary.resolve()
    project_build = args.project_build.resolve()

    cases = build_cases()
    expected = {name: status for name, (_, status) in cases.items()}

    with tempfile.TemporaryDirectory(prefix="omega-construction-test-") as tmp:
        tmp_path = Path(tmp)
        inputs_dir = tmp_path / "inputs"
        outputs_dir = tmp_path / "psi-outputs"
        inputs_dir.mkdir()
        for name, (packet, _) in cases.items():
            (inputs_dir / f"{name}.stdin").write_bytes(packet)

        psi_stdout, psi_stderr = run_psi_batch(omega, project_build, inputs_dir, outputs_dir, expected)

        for name, (packet, status) in cases.items():
            native = subprocess.run([str(binary)], input=packet, capture_output=True)
            assert native.returncode == status, (
                f"Native case {name}: expected exit {status}, got {native.returncode} (stderr={native.stderr!r})"
            )
            if status == STATUS_OK:
                assert len(native.stdout) > 0, f"Native case {name} emitted empty tape"
            else:
                assert native.stdout == b"", (
                    f"Native case {name} emitted {len(native.stdout)} stdout bytes before refusal/stop"
                )
            assert native.stdout == psi_stdout[name], (
                f"Native/Psi stdout mismatch on {name}: native={len(native.stdout)}B vs psi={len(psi_stdout[name])}B"
            )
            assert native.stderr == psi_stderr[name], (
                f"Native/Psi stderr mismatch on {name}: native={native.stderr!r} vs psi={psi_stderr[name]!r}"
            )

    print(f"PASS: all {len(cases)} closed source-set authored Build cases matched across native and Psi")


if __name__ == "__main__":
    main()
