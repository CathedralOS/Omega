"""Shared gate machinery for the tests/bootstrap/interpreted omega-* gates: a watchdog
subprocess runner, the sealed evaluator invocation, and the bound-identity
check. Gates import this file from their own directory parent."""

import hashlib
import os
import re
from pathlib import Path
import signal
import struct
import subprocess
import sys
import time


def run(command, payload, limit, label, timed_out):
    started = time.monotonic()
    print(f"{label}: started, {limit}s watchdog", flush=True)
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, start_new_session=True) as process:
        try:
            output, errors = process.communicate(payload, timeout=limit)
        except (subprocess.TimeoutExpired, KeyboardInterrupt) as failure:
            if os.name == "nt":
                subprocess.run(["taskkill", "/PID", str(process.pid), "/T", "/F"], check=False)
            else:
                # compiled.invoke starts producers in separate sessions. Let
                # its interrupt handler reap them before forcing the group down.
                try:
                    os.killpg(process.pid, signal.SIGINT)
                    process.wait(timeout=2)
                except (ProcessLookupError, subprocess.TimeoutExpired):
                    pass
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            if isinstance(failure, KeyboardInterrupt):
                raise
            raise SystemExit(f"{label}: timed out; {timed_out}")
    print(f"{label}: status {process.returncode}, {time.monotonic() - started:.3f}s", flush=True)
    return process.returncode, output, errors


def evaluate(directory, program, sealed_input, limit, label, timed_out):
    code, output, errors = run([str(directory / "evaluator.exe")],
                              struct.pack("<I", len(program)) + program + sealed_input,
                              limit, label, timed_out)
    if code != 0 or errors:
        raise SystemExit(f"{label}: evaluator failure {code}, {output[:40].hex()}, {errors!r}")
    return output


def require_identity(label, source, length, digest):
    actual = hashlib.sha256(source).hexdigest()
    if len(source) != length or actual != digest:
        raise SystemExit(
            f"{label} identity changed: {len(source)} bytes, SHA-256 {actual}")


def env_seconds(name, default):
    value = int(os.environ.get(name, default))
    if value <= 0:
        raise SystemExit(f"{name} must be positive")
    return value


def require_compiler_identity(compiler):
    manifest = Path(__file__).resolve().parents[3] / "bootstrap/omega/compiler/omega_compiler.epsilon.sources"
    try:
        rows = manifest.read_bytes().splitlines()
    except OSError as error:
        raise SystemExit(f"D manifest: {error}") from error
    if (len(rows) < 3 or rows[0] != b"EpsilonSourceClosureV1"
            or any(not row.startswith(b"member ") for row in rows[2:])):
        raise SystemExit("D manifest: expected header, single packed pin and members")
    pin = re.fullmatch(rb"# packed ([1-9][0-9]*) ([0-9a-f]{64})", rows[1])
    if not pin:
        raise SystemExit("D manifest: malformed packed identity")
    require_identity("D", compiler, int(pin[1]), pin[2].decode("ascii"))


def require_rung_identities(directory, adapter):
    """Bound Epsilon compiler, execution adapter, and D compiler identities.
    Return the checked D and Epsilon bytes so callers frame exactly that
    validated evaluator subject; callers keep their per-entry checks."""
    epsilon = (directory / "epsilon_compiler.delta").read_bytes()
    require_identity("Epsilon", epsilon, 648065,
                     "e264686391338b8208e8225161b9442f1c7acd2f4f1d97c44aabc4d340f62869")
    require_identity("execution adapter", adapter, 2150,
                     "ab79416b4278d3b132a4fd432485f1b90e868c0549af96e604e2e8da570d1baa")
    compiler = (directory / "omega_compiler.epsilon").read_bytes()
    require_compiler_identity(compiler)
    return compiler, epsilon


def require_receipt_identity(receipt):
    # ConstructionBytesV1 embeds its 128 MiB input guard in the generated
    # Gamma program. Rebuild this pin when the profile support changes.
    require_identity("Epsilon execution receipt", receipt, 736391,
                     "b16ce945b5c8771805b72348521528d9cd445e40b9ebcf9727b08e7bef2c7223")
