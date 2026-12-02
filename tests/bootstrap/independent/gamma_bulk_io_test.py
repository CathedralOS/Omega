#!/usr/bin/env python3
"""Exercise bulk Linux x86-64 stdin/stdout I/O in the native Gamma backend.

Verifies self-hosting fixpoint, empty/single/all-octet/chunked-pipe reads and
writes, exact 137,363,456-byte input capacity vs 137,363,457-byte overflow in
both application and scalar modes, closed-fd OS error exits, and Alpha backend
compilation parity.
"""
import argparse
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import threading

ROOT = Path(__file__).resolve().parents[3]


def gamma_source(native):
    base = ROOT / 'bootstrap/gamma/compiler'
    backend = 'linux_x86_64/native.gamma' if native else 'alpha/alpha_backend.gamma'
    return b'\n'.join((base / name).read_bytes() for name in ('compiler.gamma', 'frontend.gamma', backend))


def compile_gamma(compiler, source, output_path):
    proc = subprocess.run([str(compiler)], input=source, capture_output=True)
    assert proc.returncode == 0 and proc.stderr == b'', (
        output_path.name, proc.returncode, proc.stderr[:200]
    )
    output_path.write_bytes(proc.stdout)
    output_path.chmod(0o755)
    return output_path


def run_chunked_pipe(executable, chunks, read_size=None):
    """Feed input chunks over a real OS pipe and optionally drain stdout in small reads."""
    proc = subprocess.Popen(
        [str(executable)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE
    )

    def writer():
        try:
            for chunk in chunks:
                proc.stdin.write(chunk)
                proc.stdin.flush()
        finally:
            proc.stdin.close()

    t = threading.Thread(target=writer)
    t.start()
    out_parts = []
    if read_size is None:
        out_parts.append(proc.stdout.read())
    else:
        while True:
            piece = proc.stdout.read(read_size)
            if not piece:
                break
            out_parts.append(piece)
    err = proc.stderr.read()
    proc.stdout.close()
    proc.stderr.close()
    rc = proc.wait()
    t.join()
    return rc, b''.join(out_parts), err


def run_suite(host_dir, work_dir):
    seed_gamma = host_dir / 'gamma-compiler'
    native_src = gamma_source(True)
    alpha_src = gamma_source(False)

    # 1. Self-hosting fixpoint: seed -> g1 -> g2 == g3
    g1 = compile_gamma(seed_gamma, native_src, work_dir / 'gamma-1')
    g2 = compile_gamma(g1, native_src, work_dir / 'gamma-2')
    g3 = compile_gamma(g2, native_src, work_dir / 'gamma-3')
    assert g2.read_bytes() == g3.read_bytes(), 'native Gamma self-hosting fixpoint mismatch'
    print(f'PASS fixpoint: {g2.stat().st_size} bytes', flush=True)

    # 2. Alpha backend builds cleanly with the updated compiler.gamma + alpha_backend.gamma
    alpha_compiler = compile_gamma(g2, alpha_src, work_dir / 'alpha-compiler')
    tiny_scalar = b'(def main () Int 42)'
    alpha_tape = subprocess.run([str(alpha_compiler)], input=tiny_scalar, capture_output=True)
    assert alpha_tape.returncode == 0 and alpha_tape.stderr == b'' and len(alpha_tape.stdout) > 0
    print(f'PASS alpha-backend-build: {len(alpha_tape.stdout)} tape bytes', flush=True)

    # 3. Positive echo program (application mode)
    echo_src = (
        b'(def $application () Int 1)\n'
        b'(def loop ((i Int) (n Int)) Int\n'
        b'  (if (eq i n) (pair 0 1)\n'
        b'    (let u Int (write (read i))\n'
        b'      (loop (+ i 1) n))))\n'
        b'(def main () Int (loop 0 (input)))\n'
    )
    echo = compile_gamma(g2, echo_src, work_dir / 'echo')

    for label, payload in [
        ('empty', b''),
        ('zero-byte', b'\x00'),
        ('high-byte', b'\xff'),
        ('all-256-bytes', bytes(range(256))),
    ]:
        proc = subprocess.run([str(echo)], input=payload, capture_output=True)
        assert (proc.returncode, proc.stdout, proc.stderr) == (0, payload, b''), (label, proc.returncode)
        print(f'PASS positive-{label}: {len(payload)} bytes', flush=True)

    # 4. Partial-read and partial-write pipe loops
    pattern = bytes((i * 37 + 11) % 256 for i in range(1, 524289))  # 512 KiB (> 64 KiB pipe buffer)
    chunks = [
        pattern[0:1],
        pattern[1:8],
        pattern[8:21],
        pattern[21:4117],
        pattern[4117:69654],
        pattern[69654:200000],
        pattern[200000:],
    ]
    rc, out, err = run_chunked_pipe(echo, chunks, read_size=4096)
    assert (rc, err) == (0, b'') and out == pattern, (rc, len(out), len(pattern), err)
    print(f'PASS positive-chunked-pipe: {len(out)} bytes', flush=True)

    # 5. Scalar mode program
    scalar_prog = compile_gamma(g2, tiny_scalar, work_dir / 'scalar')
    proc = subprocess.run([str(scalar_prog)], input=b'ignored', capture_output=True)
    assert (proc.returncode, proc.stdout, proc.stderr) == (0, b'*', b'')
    print('PASS positive-scalar: 42', flush=True)

    # 6. Exact 137,363,456-byte input boundary vs 137,363,457-byte overflow
    len_app_src = (
        b'(def $application () Int 1)\n'
        b'(def emit_u32 ((v Int) (k Int)) Int\n'
        b'  (if (eq k 0) (pair 0 1)\n'
        b'    (let u Int (write (% v 256))\n'
        b'      (emit_u32 (/ v 256) (- k 1)))))\n'
        b'(def main () Int (emit_u32 (input) 4))\n'
    )
    len_app = compile_gamma(g2, len_app_src, work_dir / 'len-app')
    exact_limit = 137363456
    exact_payload = b'A' * exact_limit
    proc = subprocess.run([str(len_app)], input=exact_payload, capture_output=True)
    assert (proc.returncode, proc.stdout, proc.stderr) == (0, struct.pack('<I', exact_limit), b''), (
        proc.returncode, proc.stdout, proc.stderr
    )
    print(f'PASS boundary-exact-limit: {exact_limit} bytes', flush=True)

    overflow_payload = exact_payload + b'B'
    proc = subprocess.run([str(len_app)], input=overflow_payload, capture_output=True)
    assert (proc.returncode, proc.stdout, proc.stderr) == (253, b'', b''), (
        proc.returncode, proc.stdout, proc.stderr
    )
    print(f'PASS trap-overflow-app: rc={proc.returncode}', flush=True)

    proc = subprocess.run([str(scalar_prog)], input=overflow_payload, capture_output=True)
    assert (proc.returncode, proc.stdout, proc.stderr) == (3, b'', b''), (
        proc.returncode, proc.stdout, proc.stderr
    )
    print(f'PASS trap-overflow-scalar: rc={proc.returncode}', flush=True)

    # 7. OS I/O error negative controls: closed stdin, closed stdout (nonempty & empty)
    proc = subprocess.run([str(echo)], input=b'', capture_output=True, preexec_fn=lambda: os.close(0))
    assert (proc.returncode, proc.stdout, proc.stderr) == (3, b'', b''), proc.returncode
    print('PASS negative-closed-stdin: rc=3', flush=True)

    proc = subprocess.run([str(echo)], input=b'x', capture_output=True, preexec_fn=lambda: os.close(1))
    assert (proc.returncode, proc.stdout, proc.stderr) == (3, b'', b''), proc.returncode
    print('PASS negative-closed-stdout-nonempty: rc=3', flush=True)

    proc = subprocess.run([str(echo)], input=b'', capture_output=True, preexec_fn=lambda: os.close(1))
    assert (proc.returncode, proc.stdout, proc.stderr) == (0, b'', b''), proc.returncode
    print('PASS negative-closed-stdout-empty: rc=0', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--host', type=Path, help='Existing seed-built host directory (from bootstrap --delta)')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='gamma-bulk-io-') as tmp:
        work_dir = Path(tmp)
        if args.host is not None:
            host_dir = args.host
        else:
            host_dir = work_dir / 'host'
            subprocess.run(
                [str(ROOT / 'tests/bootstrap/linux_x86_64/bootstrap'), '--delta', str(ROOT), str(host_dir)],
                check=True,
            )
        run_suite(host_dir, work_dir)


if __name__ == '__main__':
    main()
