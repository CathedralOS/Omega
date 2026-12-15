"""Compile ordinary Omega source through the selected Epsilon implementation."""

# Every customer entry the harness may select is bound: the packed D closure
# plus exactly one of these gate-local files forms the evaluated customer.
ENTRY_IDENTITIES = {
    "main.epsilon": (1773,
                     "b00055a485ceea91c7a9da3d2f67300781cd2b26f0622d6f06b4605b74d58610"),
    "main_ocreq.epsilon": (19153,
                           "60bf9cecc88d541ed7772c5d20dc4c8327192479aa05a3cd0c7b56957e226538"),
    "matrix/controls.epsilon": (3565,
                           "4cfbf5e948782e914c31b30655cf78ca79bb9353024261b61402b1bb0f6c6fac"),
    "matrix/controls_b.epsilon": (2830,
                           "92beaa488636420bc7596f7415384839c3701c30d4bdbcdbe033b8c9166a3f07"),
    "matrix/controls_c.epsilon": (2860,
                           "4e23cb403427b9e96c395315e7a1f9d167214669c0fce07faf66f92478b84399"),
    "matrix/controls_d.epsilon": (2878,
                           "a75723d53d4366d8eba8b86ee9ce6401b01c82418cadb5f5fae64c1e2353dd08"),
    "matrix/controls_e.epsilon": (2821,
                           "9a4d7838d911e30847c8cc22af663b3a03cb2482088dc528faee25b9400fa690"),
    "matrix/controls_f.epsilon": (4491,
                           "cf7dd51f28fcd56a3f0e18733bc01990e9a1acc439023fa48e15a651d59cffe7"),
    "matrix/controls_g.epsilon": (3201,
                           "74a92e41fca2c8c7faf5b593752ed276fa25434058fcd4bfcf9f591bf637c97a"),
    "matrix/controls_h.epsilon": (8390,
                           "3b751d84fc3c60a1fe10b6c3377ab89f1e1cbdb7338b8e4cced79f6f2f06144d"),
    "matrix/controls_i.epsilon": (3780,
                           "8db11826d19b81e865a0be017c65ab986608152fa3c502ab0bb16147c1238f8a"),
    "matrix/controls_j.epsilon": (5607,
                           "5a003291395b9138a33b0dd491f5fbed88966b9ebdc7aa823a800c5ec5f952f2"),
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
    require_identity("Epsilon", epsilon, 623705,
                     "cc3cb7ad48a67d84befe2bb6b4cd3fc24135439498bd9584ef4d04ab4975113e")
    delta_compiler = (directory / "delta_compiler.gamma").read_bytes()
    require_identity("Delta compiler", delta_compiler, 152411,
                     "24c1265ff2b8efd3411422dfece327c24e2e3611a6781aabb9cff231545d0ee6")
    compiler = (directory / "omega_compiler.epsilon").read_bytes()
    require_identity("D", compiler, 3744500, "41ee8921e553ae4762caedad4105d0bf86b77f8fa38e8427718b1f22aab5dd93")
    subject = epsilon + adapter
    support = (directory / "support.bin").read_bytes()
    request = (b"DCREQ\x01\x00\x00" + struct.pack("<II", 1, len(subject))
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