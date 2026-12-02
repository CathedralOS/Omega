#!/usr/bin/env python3
"""Exercise compact Linux x86-64 encodings in bootstrap/gamma/compiler/linux_x86_64/native.gamma.

Verifies self-hosting fixpoint, signed 32-bit vs 64-bit immediate boundaries,
64-bit zero/nonzero branching (including values whose low 32 bits are zero),
in-place add/sub and signed 64-bit comparisons across register tiers, trap
parity with the Alpha backend, and malformed-source rejection.
"""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tests/bootstrap"))
import compiled as vm


def gamma_source(native):
    base = ROOT / "bootstrap/gamma/compiler"
    backend = "linux_x86_64/native.gamma" if native else "alpha/alpha_backend.gamma"
    return b"\n".join((base / name).read_bytes() for name in ("compiler.gamma", "frontend.gamma", backend))


def compile_gamma(compiler, source, output_path):
    proc = subprocess.run([str(compiler)], input=source, capture_output=True)
    assert proc.returncode == 0 and proc.stderr == b"", (
        output_path.name, proc.returncode, proc.stderr[:200]
    )
    output_path.write_bytes(proc.stdout)
    output_path.chmod(0o755)
    return output_path


def run_suite(host_dir, work_dir):
    seed_gamma = host_dir / "gamma-compiler"
    native_src = gamma_source(True)
    alpha_src = gamma_source(False)

    # 1. Self-hosting fixpoint: seed -> g1 -> g2 == g3
    g1 = compile_gamma(seed_gamma, native_src, work_dir / "gamma-1")
    g2 = compile_gamma(g1, native_src, work_dir / "gamma-2")
    g3 = compile_gamma(g2, native_src, work_dir / "gamma-3")
    assert g2.read_bytes() == g3.read_bytes(), "native Gamma self-hosting fixpoint mismatch"
    assert g2.stat().st_size < 70000, f"expected compact compiler < 70 KiB, got {g2.stat().st_size}"
    print(f"PASS fixpoint: {g2.stat().st_size} bytes", flush=True)

    # Build Alpha compiler for differential checks against stamped Alpha executables.
    alpha_compiler = compile_gamma(g2, alpha_src, work_dir / "alpha-compiler")

    def check_differential(name, source, payload=b"", expected_rc=0, expected_out=None):
        native_exe = compile_gamma(g2, source, work_dir / f"{name}-native")
        alpha_tape_proc = subprocess.run([str(alpha_compiler)], input=source, capture_output=True)
        assert alpha_tape_proc.returncode == 0 and alpha_tape_proc.stderr == b"", (
            name, alpha_tape_proc.returncode
        )
        tape_path = work_dir / f"{name}.tape"
        alpha_exe = work_dir / f"{name}-alpha"
        tape_path.write_bytes(alpha_tape_proc.stdout)
        vm.stamp(tape_path, alpha_exe)

        nat = subprocess.run([str(native_exe)], input=payload, capture_output=True)
        alp = subprocess.run([str(alpha_exe)], input=payload, capture_output=True)
        assert (nat.returncode, nat.stdout, nat.stderr) == (alp.returncode, alp.stdout, alp.stderr), (
            name,
            (nat.returncode, nat.stdout[:40], nat.stderr[:40]),
            (alp.returncode, alp.stdout[:40], alp.stderr[:40]),
        )
        assert nat.returncode == expected_rc and nat.stderr == b"", (name, nat.returncode, nat.stderr)
        if expected_out is not None:
            assert nat.stdout == expected_out, (name, nat.stdout.hex(), expected_out.hex())
        print(f"PASS diff-{name}: rc={nat.returncode} out={len(nat.stdout)}B", flush=True)

    # 2. Signed/unsigned 32-bit vs 64-bit immediate boundaries, zero/sign-extension,
    #    64-bit zero checks, in-place add/sub, and signed 64-bit comparisons.
    imm_and_branch_src = b"""(def $application () Int 1)
(def emit_u64 ((v Int) (k Int)) Int
  (if (eq k 0) 0
    (let ((b Int (% (+ (% v 256) 256) 256))
          (u Int (write b)))
      (emit_u64 (/ (- v b) 256) (- k 1)))))
(def emit ((v Int)) Int (emit_u64 v 8))
(def is_nz ((x Int)) Int (if x 1 0))
(def main () Int
  (let ((i32_min Int -2147483648)
        (i32_max Int 2147483647)
        (below_i32 Int -2147483649)
        (above_i32 Int 2147483648)
        (u32_max Int 4294967295)
        (i64_min Int -9223372036854775808)
        (i64_max Int 9223372036854775807)
        (hi32 Int 4294967296)
        (neg_hi32 Int -4294967296)
        (neg1 Int -1)
        (zero Int 0)
        (u0 Int (emit i32_min))
        (u1 Int (emit i32_max))
        (u2 Int (emit below_i32))
        (u3 Int (emit above_i32))
        (u3b Int (emit u32_max))
        (u4 Int (emit i64_min))
        (u5 Int (emit i64_max))
        (u6 Int (emit (- i32_min 1)))
        (u7 Int (emit (+ i32_max 1)))
        (u8 Int (emit (+ i32_min i32_min)))
        (u9 Int (emit (- i32_max i32_max)))
        (u10 Int (emit (+ neg1 1)))
        (u11 Int (write (is_nz zero)))
        (u12 Int (write (is_nz neg1)))
        (u13 Int (write (is_nz hi32)))
        (u14 Int (write (is_nz neg_hi32)))
        (u15 Int (write (is_nz i64_min)))
        (u16 Int (write (lt i32_min 0)))
        (u17 Int (write (lt i32_max above_i32)))
        (u18 Int (write (lt below_i32 i32_min)))
        (u19 Int (write (lt i64_min i64_max)))
        (u20 Int (write (lt i64_max i64_min)))
        (u21 Int (write (eq hi32 0)))
        (u22 Int (write (eq hi32 4294967296)))
        (u23 Int (write (eq (- i32_min 1) below_i32)))
        (u24 Int (write (eq (+ i32_max 1) above_i32)))
        (u25 Int (write (eq (+ u32_max 1) hi32))))
    (pair 0 1)))
"""
    expected_imm_out = (
        struct.pack(
            "<qqqqqqqqqqqq",
            -2147483648,
            2147483647,
            -2147483649,
            2147483648,
            4294967295,
            -9223372036854775808,
            9223372036854775807,
            -2147483649,
            2147483648,
            -4294967296,
            0,
            0,
        )
        + bytes([0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1])
    )
    check_differential("imm-branch-arith", imm_and_branch_src, expected_out=expected_imm_out)

    # 3. Many locals/parameters (exercising reg=0, 1<=reg<16, reg>=16 and pair heap).
    wide_frame_src = b"""(def $application () Int 1)
(def sum20 ((a0 Int) (a1 Int) (a2 Int) (a3 Int) (a4 Int)
            (a5 Int) (a6 Int) (a7 Int) (a8 Int) (a9 Int)
            (a10 Int) (a11 Int) (a12 Int) (a13 Int) (a14 Int)
            (a15 Int) (a16 Int) (a17 Int) (a18 Int) (a19 Int)) Int
  (let ((s0 Int (+ (+ (+ (+ a0 a1) (+ a2 a3)) (+ (+ a4 a5) (+ a6 a7))) (+ a8 a9)))
        (s1 Int (+ (+ (+ (+ a10 a11) (+ a12 a13)) (+ (+ a14 a15) (+ a16 a17))) (+ a18 a19))))
    (- (+ s0 s1) a0)))
(def main () Int
  (let ((v Int (sum20 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20))
        (u Int (write (% v 256))))
    (pair 0 1)))
"""
    check_differential("wide-frame", wide_frame_src, expected_out=bytes([(210 - 1) % 256]))

    # 3b. Tail-call frame reuse across 0-arg and multi-arg functions beyond call-depth 131072,
    #     plus non-tail call-depth overflow trap parity against Alpha.
    tail_loop_src = b"""(def $application () Int 1)
(def zero_tail () Int 77)
(def loop ((n Int) (acc Int)) Int
  (if (eq n 0)
    (let ((u Int (write (% acc 256))))
      (zero_tail))
    (let ((next Int (+ acc 3)))
      (loop (- n 1) next))))
(def main () Int
  (let ((r Int (loop 140000 0))
        (u Int (write r)))
    (pair 0 1)))
"""
    check_differential("tail-loop", tail_loop_src, expected_out=bytes([(140000 * 3) % 256, 77]))
    check_differential(
        "trap-call-depth",
        b"(def sink ((n Int)) Int (if (eq n 0) 0 (+ 1 (sink (- n 1)))))\n(def main () Int (sink 131073))",
        expected_rc=3,
        expected_out=b"",
    )

    # 4. Trap controls (differential against Alpha): div-by-zero, INT64_MIN / -1, pair-in-if, oob read.
    check_differential("trap-div-zero", b"(def main () Int (/ 10 0))", expected_rc=2, expected_out=b"")
    check_differential(
        "trap-min-div-neg1",
        b"(def main () Int (/ -9223372036854775808 -1))",
        expected_rc=2,
        expected_out=b"",
    )
    check_differential(
        "trap-pair-branch",
        b"(def main () Int (if (pair 1 2) 3 4))",
        expected_rc=2,
        expected_out=b"",
    )
    check_differential(
        "trap-oob-read",
        b"(def main () Int (read 0))",
        payload=b"",
        expected_rc=2,
        expected_out=b"",
    )

    # 5. Negative compiler rejection controls: malformed source must fail with exit 249 and no output.
    for label, bad_src in [
        ("unterminated", b"(def main () Int (+ 1 2"),
        ("unknown-fn", b"(def main () Int (no_such_fn 1))"),
        ("wrong-arity", b"(def f ((x Int)) Int x)\n(def main () Int (f 1 2))"),
    ]:
        proc = subprocess.run([str(g2)], input=bad_src, capture_output=True)
        assert (proc.returncode, proc.stdout, proc.stderr) == (249, b"", b""), (
            label, proc.returncode, proc.stdout[:40], proc.stderr[:40]
        )
        print(f"PASS reject-{label}: rc=249", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, help="Existing seed-built host directory (from bootstrap --delta)")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="gamma-compact-x64-") as tmp:
        work_dir = Path(tmp)
        if args.host is not None:
            host_dir = args.host
        else:
            host_dir = work_dir / "host"
            subprocess.run(
                [str(ROOT / "tests/bootstrap/linux_x86_64/bootstrap"), "--delta", str(ROOT), str(host_dir)],
                check=True,
            )
        run_suite(host_dir, work_dir)


if __name__ == "__main__":
    main()
