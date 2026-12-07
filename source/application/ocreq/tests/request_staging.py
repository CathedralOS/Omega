#!/usr/bin/env python3
"""Check OCREQ V1 framing, staging, package keys, ordering, graph, snapshots,
subject commitment, and artifact emission of a built Omega request application."""
from __future__ import annotations
from pathlib import Path
import argparse
import csv
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tests/bootstrap"))
from conformance.vectors import blake3_digest, ocreq_lineage_cases, ocreq_request

OCOUT_HEADER = b"\xffOCOUT\x01\x00"
WS_DIGEST = bytes([
    94, 25, 185, 82, 232, 246, 186, 146, 13, 51, 84, 104, 21, 81, 149, 99,
    135, 247, 142, 174, 158, 30, 57, 85, 231, 240, 6, 181, 121, 168, 154, 118,
])

# Digests of the original independent fixture bytes. Several malformed graphs
# share a Reject code, so the compiler verdict alone cannot distinguish twins.
SUBJECT_DIGESTS = {
    "single": "8caa91ff7e6ffd8e2763ea409906205c5ec22249bd9161ea75b78f78c02af7f1",
    "dag": "f51908d4575cec9e4c08efaa08e97cdcd60d35def90bb5666a948b567e300844",
    "canonical-origins": "2056b003a5c87ba7fff94b1e8b9301c28bed2a71c267f0cb4264edaa8fefe69d",
    "reversed-origins": "54a2c208714f63e3e51e45e8861cacfca05c632c1721cb87d8113f199ea2875b",
    "duplicate-package": "a95c3063e05e1ba8274b346a962344f8c3d8a67fa706ec1de7a129b11972db35",
    "reversed-packages": "a70ec625abfade4af289989c1fa9784e8f967477e7e5201863b6b2f71e759acb",
    "root-role": "860110ffa0deabae17319e7124887f33b5095893b92e21229fa2203a76afe2b9",
    "dangling-target": "85a9e49ba7ee33c181ba6c48d3c269d957b2a338ac24c1a8ba1efb7271986cfc",
    "cycle": "500ac6f4fc7192d5de29c95c2bce8c4848699d884793fac7c4040309579bb1c0",
    "unreachable": "27cdb23f6938bffdf70522359d6fc954023514ad1cbc864dc001cb93d4eabf70",
    "reversed-edges": "03e05488f5b7bec0cf125ff1ddf2bc5e155aba4f465c8746f8013e5a9a3472b8",
    "reversed-paths": "a674d9f7a2bc607a99284b89f6240ff81302c8066a2b88f9608ec8400dfe7e8e",
    "missing-parent": "4ef648294aa643b87065ac2b63dd879f170bbf0727f0aecdc0dc8da3b7994a1b",
    "invalid-source": "8036e51483837d99f46ee855265c23ef17abde2d3138aa14b6e50b4a80d84c2b",
}


def generate_subjects(omega: str) -> dict[str, bytes]:
    project = Path(__file__).with_name("subjects") / "build.omg"
    with tempfile.TemporaryDirectory(prefix="omega-ocreq-") as temporary:
        root = Path(temporary)
        inputs, outputs = root / "selectors", root / "subjects"
        inputs.mkdir()
        for name in SUBJECT_DIGESTS:
            (inputs / f"{name}.stdin").write_bytes(name.encode("ascii"))
        subprocess.run(
            [omega, "run", "--inputs", inputs, "--outputs", outputs, project],
            stdin=subprocess.DEVNULL, check=True,
        )
        with (outputs / "results.tsv").open(newline="") as report:
            rows = list(csv.DictReader(report, delimiter="\t"))
        assert sorted(row["case"] for row in rows) == sorted(SUBJECT_DIGESTS), rows
        subjects = {}
        for row in rows:
            name = row["case"]
            assert (row["termination"], row["detail"]) == ("exit", "0"), (name, row)
            stderr = (outputs / f"{name}.stderr").read_bytes()
            assert not stderr, (name, stderr)
            subject = (outputs / f"{name}.stdout").read_bytes()
            assert blake3_digest(subject).hex() == SUBJECT_DIGESTS[name], f"{name}: changed subject"
            subjects[name] = subject
        return subjects


def build_ocreq(
    subject: bytes,
    *,
    product: int = 2,
    target: bytes = b"macos_arm64",
    corrupt_commitment: bool = False,
) -> bytes:
    # Keep the commitment independent of the hash implementation in the application.
    commitment = blake3_digest(b"omega.ocreq.subject.blake3.v1\x00" + subject)
    if corrupt_commitment:
        commitment = bytes([commitment[0] ^ 0xFF]) + commitment[1:]
    invocation = struct.pack("<II", product, len(target)) + target + struct.pack("<I", 0) + commitment
    return b"OCREQ\x01\x00\x00" + struct.pack("<II", len(subject), len(invocation)) + subject + invocation


def _field(data: bytes) -> bytes:
    return struct.pack("<I", len(data)) + data


def build_single_package_subject(files: list[tuple[bytes, bytes]], pkg_name: bytes = b"app") -> bytes:
    ordered = sorted(files, key=lambda kv: kv[0])
    out = bytearray()
    out += struct.pack("<I", 1)
    out += _field(pkg_name)
    out += _field(b"\x03" + WS_DIGEST + _field(pkg_name))
    out += struct.pack("<IIIIII", 0, 0, 0, 0, 2, len(ordered))
    for path, content in ordered:
        out += struct.pack("<I", 2) + _field(path) + struct.pack("<I", 0) + _field(content)
    out += struct.pack("<III", 0, 0, 2)
    return bytes(out)


def _ocout(tag: int, space: int, code: int, coord: int, limit: int, requested: int) -> bytes:
    return OCOUT_HEADER + struct.pack("<BBHIQQQ", tag, space, 0, code, coord, limit, requested)


def _build_plan(
    grant: int | None,
    *,
    target: str = "macos_arm64",
    use_line: str = "use main.omg;",
    entry: str = "|main|::main",
) -> bytes:
    policy_line = "" if grant is None else f"    builder.proof.index_expansion_terms = {grant};\n"
    return (
        f"use {{omega}}/build.omg;\n"
        f"{use_line}\n"
        f"machine build(builder: @mutable BuildPlan) {{\n"
        f"{policy_line}"
        f"    Build::bind(builder, {target}::ProgramEntry, {entry});\n"
        f"}}\n"
    ).encode("ascii")


def check_proof_expansion_terms(program: Path) -> None:
    repo_root = Path(__file__).resolve().parents[4]
    samples_root = repo_root / "samples/spec/build/proof_expansion_terms"

    # 1. Repository sample fixtures: local (grant 4), incomplete (grant 3), invalid_local (grant 0).
    for case in ("local", "incomplete", "invalid_local"):
        case_dir = samples_root / case
        subject = build_single_package_subject([
            (b"build.omg", (case_dir / "build.omg").read_bytes()),
            (b"main.omg", (case_dir / "main.omg").read_bytes()),
        ])
        for product in (1, 2):
            req = build_ocreq(subject, product=product)
            label = f"sample-{case}-p{product}"
            if case == "local":
                if product == 1:
                    res = run_request(program, req)
                    assert res.returncode == 0 and res.stdout == b"", (label, res.returncode, res.stdout)
                else:
                    check_complete_psi(program, req, label)
            elif case == "incomplete":
                check_exact(program, req, _ocout(2, 3, 38, 1, 3, 4), label=label)
            else:
                check_reject(program, req, label, expected_code=90)

    # 2. Standalone 4-summand mathematical law across grants 0, 1, 3, 4, default (64),
    #    unequal negative twin, and second-obligation internal row coordinate.
    standalone_law = (samples_root / "local/main.omg").read_bytes()
    for grant in (1, 3):
        subj = build_single_package_subject([(b"build.omg", _build_plan(grant)), (b"main.omg", standalone_law)])
        for product in (1, 2):
            check_exact(
                program,
                build_ocreq(subj, product=product),
                _ocout(2, 3, 38, 1, grant, 4),
                label=f"standalone-grant-{grant}-p{product}",
            )
    for grant in (4, None):
        subj = build_single_package_subject([(b"build.omg", _build_plan(grant)), (b"main.omg", standalone_law)])
        res1 = run_request(program, build_ocreq(subj, product=1))
        assert res1.returncode == 0 and res1.stdout == b"", (grant, res1.returncode, res1.stdout)
        check_complete_psi(program, build_ocreq(subj, product=2), f"standalone-grant-{grant}-p2")
    bad_standalone = standalone_law.replace(b"|nat|::mul(a, d)", b"|nat|::mul(a, c)")
    check_reject(
        program,
        build_ocreq(build_single_package_subject([(b"build.omg", _build_plan(4)), (b"main.omg", bad_standalone)]), product=1),
        "standalone-unequal-negative",
        expected_code=90,
    )

    two_obligations = b"""use {omega}/language/core/math/nat.omg;
use {omega}/language/core/proof.omg;
machine first(a: |nat|::Nat, b: |nat|::Nat, c: |nat|::Nat)
    ensures |proof|::Identity::<|nat|::Nat>(
        |nat|::mul(a, |nat|::add(b, c)),
        |nat|::add(|nat|::mul(a, b), |nat|::mul(a, c))
    ) {}
machine second(a: |nat|::Nat, b: |nat|::Nat, c: |nat|::Nat, d: |nat|::Nat)
    ensures |proof|::Identity::<|nat|::Nat>(
        |nat|::mul(|nat|::add(a, b), |nat|::add(c, d)),
        |nat|::add(
            |nat|::add(|nat|::mul(a, c), |nat|::mul(a, d)),
            |nat|::add(|nat|::mul(b, c), |nat|::mul(b, d))
        )
    ) {}
public machine main() {}
"""
    check_exact(
        program,
        build_ocreq(build_single_package_subject([(b"build.omg", _build_plan(3)), (b"main.omg", two_obligations)]), product=1),
        _ocout(2, 3, 38, 2, 3, 4),
        label="two-obligations-row-2",
    )

    # 3. Record-index compatibility with trait-licensed distributivity (4 summands).
    record_trait = b"""trait RingOps<T> {
    machine add(lhs: T, rhs: T) -> T;
    machine multiply(lhs: T, rhs: T) -> T;
    ensures multiply(a, add(b, c)) == add(multiply(a, b), multiply(a, c));
    ensures multiply(a, b) == multiply(b, a);
    ensures add(a, b) == add(b, a);
}
data Indexed<N: u64> [copy] {
    value: u32;
}
machine expand_index<const A: u64, const B: u64, const C: u64, const D: u64, R: RingOps<u64>>(
    source: Indexed<R::multiply(R::add(A, B), R::add(C, D))>
) -> Indexed<R::add(R::add(R::multiply(A, C), R::multiply(A, D)), R::add(R::multiply(B, C), R::multiply(B, D)))> {
    let dst: Indexed<R::add(R::add(R::multiply(A, C), R::multiply(A, D)), R::add(R::multiply(B, C), R::multiply(B, D)))> = source;
    dst
}
public machine main() {}
"""
    for grant in (1, 3):
        subj = build_single_package_subject([(b"build.omg", _build_plan(grant)), (b"main.omg", record_trait)])
        for product in (1, 2):
            check_exact(
                program,
                build_ocreq(subj, product=product),
                _ocout(2, 3, 38, 1, grant, 4),
                label=f"record-trait-grant-{grant}-p{product}",
            )
    subj_rec4 = build_single_package_subject([(b"build.omg", _build_plan(4)), (b"main.omg", record_trait)])
    res1 = run_request(program, build_ocreq(subj_rec4, product=1))
    assert res1.returncode == 0 and res1.stdout == b"", ("record-trait-grant-4-p1", res1.returncode, res1.stdout)
    check_complete_psi(program, build_ocreq(subj_rec4, product=2), "record-trait-grant-4-p2")

    bad_record = record_trait.replace(b"R::multiply(B, D)", b"R::multiply(B, C)")
    check_reject(
        program,
        build_ocreq(build_single_package_subject([(b"build.omg", _build_plan(4)), (b"main.omg", bad_record)]), product=1),
        "record-trait-unequal-negative",
        expected_code=90,
    )
    unlicensed_record = record_trait.replace(
        b"ensures multiply(a, add(b, c)) == add(multiply(a, b), multiply(a, c));",
        b"",
    )
    check_reject(
        program,
        build_ocreq(build_single_package_subject([(b"build.omg", _build_plan(4)), (b"main.omg", unlicensed_record)]), product=1),
        "record-trait-unlicensed-negative",
        expected_code=90,
    )

    # Non-commutative trait: preserves order, rejects swapped factors.
    noncomm = record_trait.replace(b"ensures multiply(a, b) == multiply(b, a);", b"")
    res_nc_ok = run_request(
        program,
        build_ocreq(build_single_package_subject([(b"build.omg", _build_plan(4)), (b"main.omg", noncomm)]), product=1),
    )
    assert res_nc_ok.returncode == 0 and res_nc_ok.stdout == b"", ("noncomm-ok", res_nc_ok.returncode, res_nc_ok.stdout)
    noncomm_swapped = noncomm.replace(b"R::multiply(A, C)", b"R::multiply(C, A)")
    check_reject(
        program,
        build_ocreq(build_single_package_subject([(b"build.omg", _build_plan(4)), (b"main.omg", noncomm_swapped)]), product=1),
        "noncomm-swapped-negative",
        expected_code=90,
    )

    # 4. Infix record-index and domain-index compatibility proofs (4 summands).
    record_infix = b"""data Matrix<N: u64> [copy] { value: u32; }
machine expand_mat<const A: u64, const B: u64, const C: u64, const D: u64>(
    source: Matrix<(A + B) * (C + D)>
) -> Matrix<A * C + A * D + B * C + B * D> {
    source
}
public machine main() -> u8 { 0 }
"""
    for grant in (1, 3):
        check_exact(
            program,
            build_ocreq(build_single_package_subject([(b"build.omg", _build_plan(grant)), (b"main.omg", record_infix)]), product=2),
            _ocout(2, 3, 38, 1, grant, 4),
            label=f"record-infix-grant-{grant}",
        )
    check_complete_psi(
        program,
        build_ocreq(build_single_package_subject([(b"build.omg", _build_plan(4)), (b"main.omg", record_infix)]), product=2),
        "record-infix-grant-4",
    )

    domain_infix = b"""domain Dom<N: u64> on u32;
machine expand_dom<const A: u64, const B: u64, const C: u64, const D: u64>(
    src: u32 in Dom<(A + B) * (C + D)>
) -> u32 in Dom<A * C + A * D + B * C + B * D> {
    let dst: u32 in Dom<A * C + A * D + B * C + B * D> = src;
    dst
}
public machine main() {}
"""
    check_exact(
        program,
        build_ocreq(build_single_package_subject([(b"build.omg", _build_plan(3)), (b"main.omg", domain_infix)]), product=1),
        _ocout(2, 3, 38, 1, 3, 4),
        label="domain-infix-grant-3",
    )
    res_dom4 = run_request(
        program,
        build_ocreq(build_single_package_subject([(b"build.omg", _build_plan(4)), (b"main.omg", domain_infix)]), product=1),
    )
    assert res_dom4.returncode == 0 and res_dom4.stdout == b"", ("domain-infix-grant-4", res_dom4.returncode, res_dom4.stdout)

    # 5. Build routing: aliased file import and target mismatch refusal.
    aliased_plan = _build_plan(4, use_line="use app.omg as entry_mod;", entry="|entry_mod|::main")
    res_alias = run_request(
        program,
        build_ocreq(build_single_package_subject([(b"build.omg", aliased_plan), (b"app.omg", domain_infix)]), product=1),
    )
    assert res_alias.returncode == 0 and res_alias.stdout == b"", ("aliased-entry", res_alias.returncode, res_alias.stdout)
    check_reject(
        program,
        build_ocreq(
            build_single_package_subject([(b"build.omg", _build_plan(4, target="linux_x86_64")), (b"main.omg", domain_infix)]),
            product=1,
            target=b"macos_arm64",
        ),
        "target-mismatch-negative",
        expected_code=11,
    )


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
    assert fmt == 321 and vocab == 143, (label, fmt, vocab)
    return result.stdout


def main() -> None:
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("program", type=Path)
    args.add_argument(
        "--omega", default="omega", help="Omega CLI used to run the subject fixtures (default: omega on PATH)",
    )
    options = args.parse_args()
    program = options.program.resolve()

    # Reuse the bootstrap lineage vectors and test the exact staging limit.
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

    subjects = generate_subjects(options.omega)
    for name in ("single", "dag", "canonical-origins"):
        artifact = check_complete_psi(program, build_ocreq(subjects[name]), name)
        if name == "single":
            assert len(artifact) > 12, name

    check = run_request(program, build_ocreq(subjects["single"], product=1))
    assert check.returncode == 0 and check.stdout == b"", (check.returncode, check.stdout)

    for name in (
        "reversed-origins", "duplicate-package", "reversed-packages", "root-role",
        "dangling-target", "cycle", "unreachable", "reversed-edges", "reversed-paths",
        "missing-parent",
    ):
        check_reject(program, build_ocreq(subjects[name]), name, expected_code=1)
    check_reject(
        program, build_ocreq(subjects["single"], corrupt_commitment=True), "bad-commitment", expected_code=1,
    )
    check_reject(program, build_ocreq(subjects["invalid-source"]), "invalid-source")

    check_proof_expansion_terms(program)

    print("PASS: OCREQ V1 staging, package keys, ordering, graph, snapshots, commitment, proof expansion, and artifact tests")


if __name__ == "__main__":
    main()
