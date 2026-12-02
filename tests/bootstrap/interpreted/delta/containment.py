"""Validate Delta cumulative pair containment, resource-boundary refusals, and Epsilon sources."""
import argparse
import hashlib
from pathlib import Path
import struct
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from compiled import (
    ROOT, add_invocation_budget, delta_request, execute, gamma_program, gamma_request,
    pack, pack_delta_compiler, reconstruct, shell,
)
from conformance.vectors import epsilon_observations, epsilon_syntax_controls

MIB = 1024 * 1024
PROFILE1_SOURCE_LIMIT = 4 * MIB
PROFILE2_SOURCE_LIMIT = 64 * MIB
PROFILE1_SYNTAX_LIMIT = 114_294_752
PROFILE1_PAYLOAD_LIMIT = 16_777_212
PARSE_DEPTH_LIMIT = 1024
TYPE_ROWS_LIMIT = 65_536
CTOR_ROWS_LIMIT = 65_536
FUNC_ROWS_LIMIT = 32_768
ACTIVE_ENV_LIMIT = 65_536

DCOUT_PREFIX = b"\xffDCOUT\x01\x00"
IDENTITY_MAIN = b"(def main ((s Bytes)) Bytes s)\n"

ENVIRONMENT = """
. "$OMEGA_REPO_ROOT/tools/bootstrap/paths.sh"
. "$OMEGA_REPO_ROOT/tools/bootstrap/delta/compiler_env.sh"
. "$OMEGA_REPO_ROOT/tools/bootstrap/epsilon/evaluator_env.sh"
"""


def dcout_frame(tag, space, code, coordinate, limit=0, requested=0):
    return DCOUT_PREFIX + struct.pack("<BBHIQQQ", tag, space, 0, code, coordinate, limit, requested)


def decode_dcout(status, stdout):
    if stdout == b"" and 248 <= status <= 254:
        raise AssertionError(
            f"raw evaluator failure status {status} with empty stdout (never a canonical DCOUT outcome)"
        )
    if len(stdout) != 40 or not stdout.startswith(DCOUT_PREFIX):
        raise AssertionError(
            f"noncanonical compiler response: status={status}, len={len(stdout)}, head={stdout[:40]!r}"
        )
    tag, space, reserved, code, coord, limit, requested = struct.unpack_from("<BBHIQQQ", stdout, 8)
    if reserved != 0 or tag != status:
        raise AssertionError(
            f"malformed DCOUT header: status={status}, tag={tag}, reserved={reserved}"
        )
    return tag, space, code, coord, limit, requested


def check_dcout(label, actual, tag, space, code, coord, limit=0, requested=0):
    expected = (tag, dcout_frame(tag, space, code, coord, limit, requested))
    if actual != expected:
        decoded = decode_dcout(*actual)
        raise AssertionError(
            f"{label}: expected DCOUT {(tag, space, code, coord, limit, requested)}, "
            f"observed {decoded}"
        )


def check_payload_refusal(label, actual, limit=PROFILE1_PAYLOAD_LIMIT):
    tag, space, code, coord, obs_limit, requested = decode_dcout(*actual)
    if (tag, space, code, coord, obs_limit) != (2, 2, 12, limit, limit) or requested <= limit:
        raise AssertionError(
            f"{label}: expected DCOUT Incomplete resource 12 over {limit}, "
            f"observed {(tag, space, code, coord, obs_limit, requested)}"
        )
    return requested


def balanced_add_tree(nodes):
    """Build a balanced `(+ ...)` tree with exactly `nodes` `+` internal nodes."""
    if nodes == 0:
        return "1"
    left = nodes // 2
    right = nodes - 1 - left
    return f"(+ {balanced_add_tree(left)} {balanced_add_tree(right)})"


def nested_lets_source(lets_count):
    """Build a valid Delta program with `lets_count` nested lets around `s` (depth = lets_count + 1)."""
    prefix = "(def main ((s Bytes)) Bytes "
    opens = "".join(f"(let v{i} Int 0 " for i in range(lets_count))
    # The innermost let's initializer `0` is visited before its body `s`, both at depth `lets_count + 1`.
    first_deep_expr_offset = len(prefix) + len(opens) - 2
    source = (prefix + opens + "s" + ")" * lets_count + ")\n").encode("ascii")
    return source, first_deep_expr_offset


def retired_arena_corner_source():
    """Compose the 4,194,288-byte corner source (3,420,227-byte name + 129,000-node `+` tree).

    This admitted composition exhausted the retired 40,265,318-pair arena with raw status 252.
    Under the selected 3,422,447,206-pair arena it must finish all producer phases and return
    canonical DCOUT Incomplete resource 12 (payload limit), never status 252.
    """
    long_name = "a" * 3_420_227
    tree = balanced_add_tree(129_000)
    source = (
        f"(def {long_name} () Int 0)\n"
        f"(def main ((s Bytes)) Bytes (if (eq {tree} 0) s s))\n"
    ).encode("ascii")
    assert len(source) <= PROFILE1_SOURCE_LIMIT, len(source)
    return source


def literal_and_capture_composition_source():
    """Compose a 100 KiB byte literal with wide-constructor `$dp` projections and multi-batch capture merges."""
    width = 600
    fields_decl = " ".join(["Int"] * width)
    binders = " ".join(f"f{i:03d}" for i in range(width))
    # Build a 100,000-byte literal (height 18 balanced bytes_concat tree, ~3.3M lowering pairs).
    literal_bytes = "A" * 100_000
    # Nested 256-field constructor chain creating multiple extraction cuts with sibling `(+ 1 f599)`
    # extractions that exercise multi-pass `capture_merge_all` over the wide captured environment.
    spine_fields = " ".join(["Int"] * 256)
    sibs = " ".join(["(+ 1 f599)"] * 8)
    filler = " ".join(["0"] * (256 - 9))
    inner = "(+ f000 (+ f299 f599))"
    chain = inner
    for _ in range(3):
        chain = f"(keep (S {filler} {sibs} {chain}))"
    source = (
        f"(data W (W {fields_decl}))\n"
        f"(data S (S {spine_fields}))\n"
        f"(def keep ((s S)) Int 0)\n"
        f"(def use_w ((w W)) Int (match w ((W {binders}) {chain})))\n"
        f'(def main ((s Bytes)) Bytes (if (eq (use_w (W {" ".join(["1"] * width)})) 0) "{literal_bytes}" s))\n'
    ).encode("ascii")
    assert len(source) <= PROFILE1_SOURCE_LIMIT, len(source)
    return source, b"A" * 100_000


def heavy_capture_merge_source(width, cuts):
    """Stress multi-pass heavy+light `capture_merge_all` with `width` active locals across `cuts` cuts."""
    fields_decl = " ".join(["Int"] * width)
    binders = " ".join(f"f{i:04d}" for i in range(width))
    refs = " ".join(f"f{i:04d}" for i in range(width))
    spine_fields = " ".join(["Int"] * 256)
    sibs = " ".join([f"(+ 1 f{width - 1:04d})"] * 15)
    filler = " ".join(["0"] * (256 - 16))
    # Inner expression references all `width` fields (reconstructing W).
    chain = f"(sink (W {refs}))"
    for _ in range(cuts):
        chain = f"(sink_s (S {filler} {sibs} {chain}))"
    source = (
        f"(data W (W {fields_decl}))\n"
        f"(data S (S {spine_fields}))\n"
        f"(def sink ((w W)) Int 0)\n"
        f"(def sink_s ((s S)) Int 0)\n"
        f"(def stress ((w W)) Int (match w ((W {binders}) {chain})))\n"
        f"(def main ((s Bytes)) Bytes s)\n"
    ).encode("ascii")
    assert len(source) <= PROFILE1_SOURCE_LIMIT, len(source)
    return source


def type_row_cases():
    prefix = "(data T00000 (C00000 Missing))\n" + "".join(
        f"(data T{i:05d} (C{i:05d}))\n" for i in range(1, TYPE_ROWS_LIMIT - 2)
    )
    exact = (prefix + "(def main ((s Bytes)) Bytes s)\n").encode("ascii")
    over = (prefix + "(data T65534 (C65534))\n(def main ((s Bytes)) Bytes s)\n").encode("ascii")
    dup = (prefix + "(data T00000 (C65534))\n(def main ((s Bytes)) Bytes s)\n").encode("ascii")
    return [
        ("type_rows exact (65,536 total -> unknown Missing)", exact, (1, 1, 11, 21, 0, 0)),
        ("type_rows adjacent (65,537 -> Incomplete 2)", over,
         (2, 1, 2, len(prefix) + 6, TYPE_ROWS_LIMIT, TYPE_ROWS_LIMIT + 1)),
        ("type_rows duplicate at capacity (-> Reject 6)", dup, (1, 1, 6, len(prefix) + 6, 0, 0)),
    ]


def constructor_row_cases():
    prefix = "(data T (C00000 Missing)" + "".join(
        f" (C{i:05d})" for i in range(1, CTOR_ROWS_LIMIT)
    )
    exact = (prefix + ")\n(def main ((s Bytes)) Bytes s)\n").encode("ascii")
    over = (prefix + " (C65536))\n(def main ((s Bytes)) Bytes s)\n").encode("ascii")
    dup = (prefix + " (C00000))\n(def main ((s Bytes)) Bytes s)\n").encode("ascii")
    return [
        ("constructor_rows exact (65,536 -> unknown Missing)", exact, (1, 1, 11, 16, 0, 0)),
        ("constructor_rows adjacent (65,537 -> Incomplete 3)", over,
         (2, 1, 3, len(prefix) + 2, CTOR_ROWS_LIMIT, CTOR_ROWS_LIMIT + 1)),
        ("constructor_rows duplicate at capacity (-> Reject 7)", dup, (1, 1, 7, len(prefix) + 2, 0, 0)),
    ]


def function_row_cases():
    prefix = "(data Flag (Off) (On))\n(def f00000 () Missing 0)\n" + "".join(
        f"(def f{i:05d} () Int 0)\n" for i in range(1, FUNC_ROWS_LIMIT)
    )
    exact = prefix.encode("ascii")
    over = (prefix + "(def f32768 () Int 0)\n").encode("ascii")
    dup = (prefix + "(def f00000 () Int 0)\n").encode("ascii")
    return [
        ("function_rows exact (32,768 -> unknown Missing)", exact, (1, 1, 11, exact.index(b"Missing"), 0, 0)),
        ("function_rows adjacent (32,769 -> Incomplete 4)", over,
         (2, 1, 4, over.index(b"f32768"), FUNC_ROWS_LIMIT, FUNC_ROWS_LIMIT + 1)),
        ("function_rows duplicate at capacity (-> Reject 8)", dup, (1, 1, 8, len(prefix) + 5, 0, 0)),
    ]


def active_env_cases():
    params = " ".join(f"(v{i:05d} Int)" for i in range(ACTIVE_ENV_LIMIT))
    head = f"(data Box (Box Int))\n(def f ({params}"
    exact = (head + ") Missing 0)\n").encode("ascii")
    over_param = (head + " (v65536 Int)) Int 0)\n").encode("ascii")
    over_let = (head + ") Int (let extra Int 0 0))\n").encode("ascii")
    over_pat = (head + ") Int (match (Box 0) ((Box extra) 0)))\n").encode("ascii")
    return [
        ("active_env exact 65,536 params (-> unknown Missing)", exact,
         (1, 1, 11, exact.index(b"Missing"), 0, 0)),
        ("active_env adjacent 65,537th param (-> Incomplete 5)", over_param,
         (2, 1, 5, over_param.index(b"v65536"), ACTIVE_ENV_LIMIT, ACTIVE_ENV_LIMIT + 1)),
        ("active_env 65,536 params + let (-> Incomplete 5)", over_let,
         (2, 1, 5, over_let.index(b"extra"), ACTIVE_ENV_LIMIT, ACTIVE_ENV_LIMIT + 1)),
        ("active_env 65,536 params + pattern (-> Incomplete 5)", over_pat,
         (2, 1, 5, over_pat.index(b"extra"), ACTIVE_ENV_LIMIT, ACTIVE_ENV_LIMIT + 1)),
    ]


def syntax_storage_cases():
    # Parser: 8*L + 5*A + 1 pairs. 357,169 empty lists + 3 atoms = 2,857,368 pairs (114,294,720 bytes).
    exact_parse = ("()" * 357_169 + "a a a").encode("ascii")
    over_parse = ("()" * 357_170 + "a a a").encode("ascii")
    # Grammar transfer: 59,528 copies of `(def f () Int 0)` = 36 parse + 12 grammar = 48 pairs each;
    # total 59,528 * 48 + 1 = 2,857,345 pairs (114,293,800 bytes) -> completes grammar, hits Reject 8.
    unit = "(def f () Int 0)"
    exact_gram = (unit * 59_528).encode("ascii")
    over_gram = (unit * 59_529).encode("ascii")
    return [
        ("syntax_storage exact parser limit (-> Reject 4)", exact_parse, (1, 1, 4, 1, 0, 0)),
        ("syntax_storage adjacent parser EOF (-> Incomplete 7)", over_parse,
         (2, 1, 7, len(over_parse), PROFILE1_SYNTAX_LIMIT, 114_295_040)),
        ("syntax_storage exact grammar transfer (-> Reject 8)", exact_gram, (1, 1, 8, 21, 0, 0)),
        ("syntax_storage adjacent grammar transfer (-> Incomplete 7)", over_gram,
         (2, 1, 7, 952_416, PROFILE1_SYNTAX_LIMIT, 114_294_760)),
    ]


def run_compile(runner, prefix, request, seconds):
    return execute(runner, prefix + request, seconds)


def run_receipt(host, host_runner, receipt, payload, work, name, seconds):
    artifact = None if host == "gamma" else work / (name + (".tape" if host == "alpha" else ".elf"))
    prog_runner, prog_prefix = gamma_program(host, host_runner, receipt, artifact, seconds)
    return execute(prog_runner, prog_prefix + payload, seconds)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new artifact directory")
    parser.add_argument("--host", choices=("gamma", "alpha", "linux"), required=True)
    parser.add_argument("--runner", type=Path, help="seed-built Gamma compiler for alpha or linux")
    parser.add_argument(
        "--suite",
        choices=("quick", "boundaries", "compositions", "epsilon", "all"),
        default="quick",
        help="select which validation groups to run",
    )
    add_invocation_budget(parser)
    args = parser.parse_args()
    if (args.runner is None) != (args.host == "gamma"):
        parser.error("--runner is required only for the alpha and linux hosts")

    work = args.directory.resolve()
    work.mkdir(parents=True)

    # Verify canonical Delta compiler + support identities before materializing.
    shell(ENVIRONMENT + """
        materialize_delta_compiler "$1/delta_compiler.gamma"
        materialize_delta_support "$1/support.bin"
    """, work)
    compiler_source = (work / "delta_compiler.gamma").read_bytes()
    support = (work / "support.bin").read_bytes()
    print(
        f"Canonical Delta compiler: {len(compiler_source)} bytes, "
        f"sha256 {hashlib.sha256(compiler_source).hexdigest()}",
        flush=True,
    )

    if args.host == "gamma":
        reconstruct(work, seconds=args.seconds)
        host_runner = work / "reference"
        ref_evaluator = host_runner
        artifact = None
    else:
        reconstruct(work, seconds=args.seconds)
        ref_evaluator = work / "reference"
        host_runner = args.runner.resolve()
        artifact = work / ("delta_compiler.tape" if args.host == "alpha" else "delta_compiler.elf")
    runner, prefix = gamma_program(args.host, host_runner, compiler_source, artifact, args.seconds)

    passed = 0

    def step(label, fn):
        nonlocal passed
        started = time.monotonic()
        detail = fn()
        elapsed = time.monotonic() - started
        suffix = f" ({detail})" if detail else ""
        print(f"[PASS] {label}{suffix} [{elapsed:.3f}s]", flush=True)
        passed += 1

    want_quick = args.suite in ("quick", "boundaries", "all")
    want_full_bounds = args.suite in ("boundaries", "all")
    want_compositions = args.suite in ("compositions", "all")
    want_epsilon = args.suite in ("epsilon", "all")

    if want_quick:
        # Resource 1 (source_bytes) for both profiles + support custody + parse_depth exact/adjacent.
        for profile, limit in ((1, PROFILE1_SOURCE_LIMIT), (2, PROFILE2_SOURCE_LIMIT)):
            hdr_exact = b"DCREQ\x01\x00\x00" + struct.pack("<II", profile, limit)
            hdr_over = b"DCREQ\x01\x00\x00" + struct.pack("<II", profile, limit + 1)
            step(
                f"profile {profile} source_bytes exact ({limit:,})",
                lambda h=hdr_exact: check_dcout(
                    "source_bytes exact", run_compile(runner, prefix, h, args.seconds), 1, 4, 1, 16
                ),
            )
            step(
                f"profile {profile} source_bytes adjacent ({limit + 1:,})",
                lambda h=hdr_over, lim=limit: check_dcout(
                    "source_bytes adjacent",
                    run_compile(runner, prefix, h, args.seconds),
                    2, 4, 1, 12, lim, lim + 1,
                ),
            )

        # Support custody refusals (space 5).
        short_support = delta_request(IDENTITY_MAIN, support[:-1], 1)
        step(
            "support_section incomplete (space 5 code 1)",
            lambda: check_dcout(
                "incomplete_support_section",
                run_compile(runner, prefix, short_support, args.seconds),
                1, 5, 1, len(short_support),
            ),
        )
        corrupt_support = support[:-1] + bytes([support[-1] ^ 1])
        corrupt_req = delta_request(IDENTITY_MAIN, corrupt_support, 1)
        step(
            "support_section member_mismatch (space 5 code 2)",
            lambda: check_dcout(
                "member_mismatch",
                run_compile(runner, prefix, corrupt_req, args.seconds),
                1, 5, 2, 16 + len(IDENTITY_MAIN) + len(support) - 1303,
            ),
        )

        # Resource 8: parse_depth exact 1,024 (compile + execute!) and adjacent 1,025 (Incomplete 8).
        exact_depth_src, _ = nested_lets_source(PARSE_DEPTH_LIMIT - 1)
        over_depth_src, over_leaf = nested_lets_source(PARSE_DEPTH_LIMIT)

        def check_exact_depth():
            status, receipt = run_compile(
                runner, prefix, delta_request(exact_depth_src, support, 1), args.seconds
            )
            if status != 0 or not receipt:
                decode_dcout(status, receipt)
                raise AssertionError(f"parse_depth 1024 failed with status {status}")
            res = execute(ref_evaluator, gamma_request(receipt, b"depth1024"), args.seconds)
            if res != (0, b"depth1024"):
                raise AssertionError(f"parse_depth 1024 receipt execution got {res!r}")
            return f"{len(receipt)} Gamma bytes, executed ok on selected Gamma evaluator"

        step("parse_depth exact (1,024 -> compile & execute)", check_exact_depth)
        step(
            "parse_depth adjacent (1,025 -> Incomplete 8)",
            lambda: check_dcout(
                "parse_depth 1025",
                run_compile(runner, prefix, delta_request(over_depth_src, support, 1), args.seconds),
                2, 1, 8, over_leaf, PARSE_DEPTH_LIMIT, PARSE_DEPTH_LIMIT + 1,
            ),
        )

    if want_full_bounds:
        for group in (type_row_cases(), constructor_row_cases(), function_row_cases(),
                      active_env_cases(), syntax_storage_cases()):
            for label, src, expected_tuple in group:
                step(
                    label,
                    lambda s=src, exp=expected_tuple, lbl=label: check_dcout(
                        lbl,
                        run_compile(runner, prefix, delta_request(s, support, 1), args.seconds),
                        *exp,
                    ),
                )

    if want_compositions:
        # 1. Multi-axis literal + wide-constructor + multi-batch capture merge (compiles & executes!).
        lit_cap_src, expected_out = literal_and_capture_composition_source()

        def check_lit_cap():
            status, receipt = run_compile(
                runner, prefix, delta_request(lit_cap_src, support, 1), args.seconds
            )
            if status != 0 or not receipt:
                decoded = decode_dcout(status, receipt)
                raise AssertionError(f"literal+capture failed with status {status}: DCOUT {decoded}")
            res = execute(ref_evaluator, gamma_request(receipt, b""), args.seconds)
            if res != (0, expected_out):
                raise AssertionError(
                    f"literal+capture execution mismatch: status={res[0]}, len={len(res[1])}"
                )
            return f"{len(lit_cap_src):,} Delta -> {len(receipt):,} Gamma bytes, executed 100,000-byte output on selected Gamma evaluator"

        step("composition: 100 KiB byte literal + 600-field wide match + capture merges", check_lit_cap)

        # 2. Heavy-light multi-batch capture merge positive (2,000 locals x 16 cuts x 15 sibling merges -> compile & execute).
        heavy_pos_src = heavy_capture_merge_source(2_000, 16)

        def check_heavy_pos():
            status, receipt = run_compile(
                runner, prefix, delta_request(heavy_pos_src, support, 1), args.seconds
            )
            if status != 0 or not receipt:
                decoded = decode_dcout(status, receipt)
                raise AssertionError(f"heavy-light positive failed with status {status}: DCOUT {decoded}")
            res = execute(ref_evaluator, gamma_request(receipt, b"hl-ok"), args.seconds)
            if res != (0, b"hl-ok"):
                raise AssertionError(f"heavy-light positive execution got {res!r}")
            return f"{len(heavy_pos_src):,} Delta -> {len(receipt):,} Gamma bytes, executed ok on selected Gamma evaluator"

        step("composition: 2,000 locals x 16 cuts x 15 sibling merges (compile & execute)", check_heavy_pos)

        # 3. Heavy-light multi-batch capture merge refusal (6,000 locals x 125 cuts x 15 sibling merges -> DCOUT 12, not 252).
        heavy_ref_src = heavy_capture_merge_source(6_000, 125)

        def check_heavy_ref():
            actual = run_compile(runner, prefix, delta_request(heavy_ref_src, support, 1), args.seconds)
            req = check_payload_refusal("heavy-light capture merge refusal", actual)
            return f"{len(heavy_ref_src):,} Delta bytes -> DCOUT Incomplete 12 (requested {req:,} bytes)"

        step("composition: 6,000 locals x 125 cuts x 15 sibling merges (-> DCOUT 12)", check_heavy_ref)

        # 4. Exact 4,194,288-byte retired-arena-killer composition (3.42 MiB name + 129,000 `+` tree).
        corner_src = retired_arena_corner_source()

        def check_corner():
            actual = run_compile(runner, prefix, delta_request(corner_src, support, 1), args.seconds)
            req = check_payload_refusal("retired-arena corner composition", actual)
            return f"{len(corner_src):,} Delta bytes -> DCOUT Incomplete 12 (requested {req:,} bytes)"

        step("composition: 3.42 MiB identifier + 129,000-node `+` tree (-> DCOUT 12)", check_corner)

    if want_epsilon:
        shell(ENVIRONMENT + """
            materialize_epsilon_evaluator "$1/epsilon.delta"
            require_epsilon_evaluator_entry_identity
        """, work)
        closure = (work / "epsilon.delta").read_bytes()
        subject = closure + (ROOT / "bootstrap/epsilon/interpreter.delta").read_bytes()

        def check_epsilon_compile_and_run():
            status, receipt = run_compile(
                runner, prefix, delta_request(subject, support, 1), args.seconds
            )
            if status != 0 or not receipt:
                decode_dcout(status, receipt)
                raise AssertionError(f"Epsilon compilation failed with status {status}")
            receipt_path = work / "epsilon.gamma"
            receipt_path.write_bytes(receipt)
            shell(ENVIRONMENT + 'require_epsilon_evaluator_entry_receipt_identity "$1"', receipt_path)
            artifact = None if args.host == "gamma" else work / (
                "epsilon.tape" if args.host == "alpha" else "epsilon.elf"
            )
            eps_runner, eps_prefix = gamma_program(args.host, host_runner, receipt, artifact, args.seconds)
            cases = (*epsilon_observations(closure), *epsilon_syntax_controls(closure))
            for label, payload, expected in cases:
                actual = execute(eps_runner, eps_prefix + payload, args.seconds)
                if actual != expected:
                    raise AssertionError(f"Epsilon {label}: expected {expected!r}, observed {actual!r}")
            return (
                f"{len(subject):,} Delta -> bound {len(receipt):,}-byte receipt "
                f"sha256={hashlib.sha256(receipt).hexdigest()[:12]}..., "
                f"{len(cases)}/{len(cases)} Epsilon observations passed"
            )

        step("actual Epsilon sources -> bound receipt + language/syntax controls", check_epsilon_compile_and_run)

    print(f"Delta containment gate ({args.host}, {args.suite}): {passed} passed, 0 failed", flush=True)


if __name__ == "__main__":
    main()
