"""Compile ordinary Omega source through the selected Epsilon implementation."""

# Every customer entry the harness may select is bound: the packed D closure
# plus exactly one of these gate-local files forms the evaluated customer.
ENTRY_IDENTITIES = {
    "main.epsilon": (1769,
                     "bace9f5a9c53b50e06a263717aaf52001f1da909c0ed4240faeea4a7f5480f0f"),
    "main_ocreq.epsilon": (12706,
                           "55d3dc3b0e69e1b8bbf51192859bd30652c4902063f26b86a6a01cf4bf0d25c7"),
    "matrix/controls.epsilon": (3561,
                           "34b3d127ce2ac66d579e24f0bdc54c1de87e7353b4103bbdf446e0b4bbd807c8"),
    "matrix/controls_b.epsilon": (2826,
                           "8da1f66e08d53eac3626ce4b32054b468d863b74ae98b10c3d677a210f9f861a"),
    "matrix/controls_c.epsilon": (2856,
                           "4fa109fa4980fd28815ef66d112a2199f63b23a5c401f9c51e220389f84911a6"),
    "matrix/controls_d.epsilon": (2874,
                           "2c9f887ad27ec4c44f711a421832cd1a8a606ea62c3f6c187b4bf00ca4d815ed"),
    "matrix/controls_e.epsilon": (2817,
                           "3b849f35037467ec06a520029857d9d1ff0b6a69153259297cecbf70f5cbe148"),
    "matrix/controls_f.epsilon": (4487,
                           "5b8cf40774b4363385833c5ab60526706df1453aee003d0fbe766fa8610d7d59"),
    "matrix/controls_g.epsilon": (3197,
                           "2f509f0301fa358fd524c9aea1ec4a02d9e2a449fec9db82e43427ee23167c5b"),
    "matrix/controls_h.epsilon": (8386,
                           "bd9b4b859b445bb85aaf1b6bf39869c3756d6e6096478c1644ed7dc4629a2444"),
    "matrix/controls_i.epsilon": (3776,
                           "9949699e2cbe09335c8b71887f7ca97e86233f4474e542c5963fcd600381fc66"),
    "matrix/controls_j.epsilon": (5603,
                           "aab5a0d89d66eb2cebabffc5d9b6d29dfabbe5a6151402a37329f02347a8dade"),
}

import argparse
import hashlib
import os
from pathlib import Path
import signal
import struct
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from gate_lib import (env_seconds, evaluate, require_identity,  # noqa: E402
                    require_receipt_identity, run)


sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "conformance"))
from vectors import ocreq_request


def main():
    arguments = argparse.ArgumentParser()
    arguments.add_argument("directory", type=Path)
    arguments.add_argument("adapter", type=Path)
    arguments.add_argument("--source", type=Path)
    arguments.add_argument("--expect", type=int)
    arguments.add_argument("--expect-compile", type=int, choices=range(5), default=0)
    arguments.add_argument("--ocreq", action="store_true")
    arguments.add_argument("--diagnostic", action="store_true")
    arguments.add_argument("--controls", action="store_true")
    arguments.add_argument("--controls-b", action="store_true")
    arguments.add_argument("--controls-c", action="store_true")
    arguments.add_argument("--controls-d", action="store_true")
    arguments.add_argument("--controls-e", action="store_true")
    arguments.add_argument("--controls-f", action="store_true")
    arguments.add_argument("--controls-g", action="store_true")
    arguments.add_argument("--controls-h", action="store_true")
    arguments.add_argument("--controls-i", action="store_true")
    arguments.add_argument("--controls-j", action="store_true")
    arguments.add_argument("--identity", action="store_true")
    options = arguments.parse_args()
    directory = options.directory.resolve()
    gate = Path(__file__).resolve().parents[2] / "conformance/omega"
    selected = [options.controls, options.controls_b, options.controls_c,
                options.controls_d, options.controls_e, options.controls_f,
                options.controls_g, options.controls_h, options.controls_i,
                options.controls_j]
    if sum(1 for flag in selected if flag) > 1:
        arguments.error("controls parts are separate runs")
    if any(selected) and \
            (options.source or options.expect is not None or options.expect_compile):
        arguments.error("controls cannot be combined with source or expected-outcome options")
    expected_exit = options.expect if options.expect is not None else int((gate / "expected.txt").read_text())
    controls = any(selected)
    if options.ocreq and options.diagnostic:
        arguments.error("--ocreq and --diagnostic select different entries")
    if options.ocreq and controls:
        arguments.error("the OCREQ request route does not drive the diagnostic controls")
    if options.diagnostic and controls:
        arguments.error("the diagnostic adapter does not drive the controls")
    source = b"" if controls else (options.source or gate / "program.omg").read_bytes()
    limit = env_seconds("OMEGA_EXECUTABLE_OBSERVATION_SECONDS", "14400")
    adapter = options.adapter.read_bytes()
    require_identity("execution adapter", adapter, 2150,
                     "ab79416b4278d3b132a4fd432485f1b90e868c0549af96e604e2e8da570d1baa")
    epsilon = (directory / "epsilon_compiler.delta").read_bytes()
    require_identity("Epsilon", epsilon, 647533,
                     "390b3cd185f478409b883491bb8912560a4f6a319b1003d8706bc298e0d37255")
    delta_compiler = (directory / "delta_compiler.gamma").read_bytes()
    require_identity("Delta compiler", delta_compiler, 152411,
                     "24c1265ff2b8efd3411422dfece327c24e2e3611a6781aabb9cff231545d0ee6")
    compiler = (directory / "omega_compiler.epsilon").read_bytes()
    require_identity("D", compiler, 4392184, "2bc49a283cfe10172b71d39e553fc56f2605369f01cf0c10fbb4bde947ed64ff")
    subject = epsilon + adapter
    support = (directory / "support.bin").read_bytes()
    request = (b"DCREQ\x01\x00\x00" + struct.pack("<II", 2, len(subject))
               + subject + support)
    # The controls matrix splits across ten customers, so each part ends by
    # republishing the same successful tape and carries the same expected
    # observation. The split predates the V5 arena growth: the retired
    # 40,265,318-node pair arena could not retain even an eighteen-invocation
    # half, and the ten-way shape remains the bounded evaluated form.
    entry_name = ("matrix/controls.epsilon" if options.controls else
                  "matrix/controls_b.epsilon" if options.controls_b else
                  "matrix/controls_c.epsilon" if options.controls_c else
                  "matrix/controls_d.epsilon" if options.controls_d else
                  "matrix/controls_e.epsilon" if options.controls_e else
                  "matrix/controls_f.epsilon" if options.controls_f else
                  "matrix/controls_g.epsilon" if options.controls_g else
                  "matrix/controls_h.epsilon" if options.controls_h else
                  "matrix/controls_i.epsilon" if options.controls_i else
                  "matrix/controls_j.epsilon" if options.controls_j else
                  "main.epsilon" if options.diagnostic else
                  "main_ocreq.epsilon")
    entry = (gate / entry_name).read_bytes()
    entry_size, entry_sha256 = ENTRY_IDENTITIES[entry_name]
    require_identity(f"{entry_name} customer entry", entry,
                     entry_size, entry_sha256)
    customer = compiler + entry
    print(f"Compiler customer: {len(customer)} bytes, sha256 {hashlib.sha256(customer).hexdigest()}", flush=True)
    print(f"Omega source: {len(source)} bytes, sha256 {hashlib.sha256(source).hexdigest()}", flush=True)
    # The gate's entry is the real compiler request route: an OCREQ V1 frame
    # whose subject carries one application package snapshotting the source
    # file, and whose invocation selects the alpha_bootstrap_tape product on
    # the alpha_bootstrap profile with the SHA-256 subject commitment bound.
    # --ocreq is the explicit spelling of that default route; --diagnostic
    # keeps the raw-source adapter lane for refusal coverage.
    request_route = options.ocreq or not (controls or options.diagnostic)
    if request_route:
        snapshot_path = Path(options.source).name.encode() if options.source \
            else b"program.omg"
        sealed_input = ocreq_request(source, snapshot_path)
        print(f"OCREQ request: {len(sealed_input)} bytes, "
              f"sha256 {hashlib.sha256(sealed_input).hexdigest()}", flush=True)
    else:
        sealed_input = source
        print(f"Omega source: {len(sealed_input)} bytes, "
              f"sha256 {hashlib.sha256(sealed_input).hexdigest()}", flush=True)
    if options.identity:
        # Host-free leg: every bound identity above is checked and the request,
        # customer, and sealed-input byte streams are fully assembled; only the
        # evaluator executions need a seed host.
        (directory / "evaluator.exe").stat()
        print(f"Omega executable: identity legs green; execution legs need a "
              f"seed host ({len(request)}-byte receipt request, "
              f"{len(customer)}-byte customer, {len(sealed_input)}-byte sealed "
              f"input)", flush=True)
        return
    receipt_limit = env_seconds("OMEGA_EXECUTABLE_RECEIPT_SECONDS", "1800")
    # The receipt depends only on the pinned delta compiler and request, so the
    # controls matrix may share one reconstruction through an optional cache;
    # the pinned identity check below still applies to cached bytes.
    receipt_cache = os.environ.get("OMEGA_EXECUTABLE_RECEIPT_CACHE")
    receipt = None
    if receipt_cache and Path(receipt_cache).exists():
        receipt = Path(receipt_cache).read_bytes()
        print("Epsilon receipt reconstruction: cache hit", flush=True)
    if receipt is None:
        receipt = evaluate(directory, delta_compiler,
                           request, receipt_limit, "Epsilon receipt reconstruction",
                           "no compiler judgment")
    require_receipt_identity(receipt)
    if receipt_cache and not Path(receipt_cache).exists():
        Path(receipt_cache).write_bytes(receipt)
    observation = evaluate(directory, receipt,
                           struct.pack("<I", len(customer)) + customer + sealed_input,
                           limit, "Omega source to Alpha tape", "no compiler judgment")
    if controls:
        expected_tape = bytes.fromhex("13 0b00000000000000 00 00 01 00 2a00000000000000 14")
        if observation != b"\x00\x00\x00\x00\x00C" + expected_tape:
            raise SystemExit(f"Compiler controls failed: {observation[:40].hex()}")
        print("PASS: controls part folded operations, literal bounds, entry selection, refusals and reset")
        observation = observation[:5] + observation[6:]
    expected_prefix = b"\x00" + struct.pack("<i", options.expect_compile)
    if observation[:5] != expected_prefix:
        raise SystemExit(f"Unexpected compiler outcome: {observation[:40].hex()}")
    if options.expect_compile:
        refusal = observation[5:]
        if request_route:
            # The request route publishes exactly one closed OCOUT V1 frame
            # on every refusal: identity, matching outcome tag, and the
            # 40/48-byte extents the contract defines.
            if len(refusal) not in (40, 48) or \
                    refusal[:8] != b"\xffOCOUT\x01\x00" or \
                    refusal[8] != options.expect_compile:
                raise SystemExit(
                    f"Refusal did not publish its OCOUT frame: {refusal[:40].hex()}")
            print("Expected compiler refusal with its OCOUT frame", flush=True)
            return
        if refusal:
            raise SystemExit("Failed compilation published a partial tape")
        print("Expected compiler refusal with no artifact", flush=True)
        return
    tape = observation[5:]
    if not tape:
        raise SystemExit("Successful compilation emitted no tape")
    temporary = directory / "program.tape.pending"
    temporary.write_bytes(tape)
    os.replace(temporary, directory / "program.tape")
    code, output, errors = run(["sh", str(Path(__file__).with_name("execute.sh")), str(directory)], b"", 30,
                               "Emitted Alpha program",
                               "Alpha execution did not finish")
    if code != expected_exit or output or errors:
        raise SystemExit(f"Program result {code}, stdout {output!r}, stderr {errors!r}; expected {expected_exit}")
    print(f"PASS: {options.source or gate / 'program.omg'} -> {directory / 'program.tape'} -> exit {code}")


if __name__ == "__main__":
    main()