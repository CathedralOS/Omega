"""Compile ordinary Omega source through the selected Epsilon implementation."""

# Every customer entry the harness may select is bound: the packed D closure
# plus exactly one of these gate-local files forms the evaluated customer.
ENTRY_IDENTITIES = {
    "main.epsilon": (1769,
                     "bace9f5a9c53b50e06a263717aaf52001f1da909c0ed4240faeea4a7f5480f0f"),
    "main_ocreq.epsilon": (21962,
                           "622adb33f23bdf9ca90d11cf94d2f6277926aa987184e50875c67a7d3048757d"),
    "matrix/controls.epsilon": (3561,
                           "34b3d127ce2ac66d579e24f0bdc54c1de87e7353b4103bbdf446e0b4bbd807c8"),
    "matrix/controls_b.epsilon": (3415,
                           "a203b581fa3ef00b269a260ba70f5a106451343646c11b2506a2becd986861e0"),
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
import json
import os
import platform
from pathlib import Path
import signal
import struct
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from gate_lib import (env_seconds, evaluate, require_identity,  # noqa: E402
                    require_receipt_identity, require_rung_identities, run)


sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "conformance"))
from vectors import (OCREQ_SUBJECT_LIMIT, OCREQ_INVOCATION_LIMIT, alpha_invocation,
                     blake3_digest, ocreq_package_row, ocreq_request, ocreq_snapshot)


def deployment_record(data):
    return struct.pack("<I", len(data)) + blake3_digest(data)


def core_deployment(entry, root, verified_request=None):
    """Bind installed sources independently of the submitted compiler request."""
    original = sys.path.copy()
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    try:
        from independent import construct
        from independent.services.process_domain import epsilon_literal
    finally:
        sys.path[:] = original

    library = construct.installed_library(root, None)
    rows = {}
    for path, contents in construct.installed_core(library, b"core"):
        construct.add_snapshot_file(rows, path, contents)
    default = rows.get(b"defaults/build.omg")
    if default is None or b"build.omg" in rows:
        raise SystemExit("Expected installed core with defaults/build.omg and no local Build")
    name = b"omega_language_core"
    core_id = construct.snapshot_identity(rows)
    default_id = hashlib.sha256(default[1]).digest()
    image = (core_id + default_id
             + struct.pack("<I", len(name)) + name + struct.pack("<I", 1)
             + ocreq_snapshot(construct.snapshot_entries(rows)))
    hook = b'self.run(self.console.remaining_input, "", "");'
    if entry.count(hook) != 1:
        raise SystemExit("OCREQ core deployment hook changed")
    # Only core is appended to the request. The catalog is an independent
    # sequence of (u32 length, BLAKE3) records over whole OCREQ owner rows.
    catalog = bytearray()
    library_id = construct.tree_identity(library, blake3_digest)
    for name, directory in construct.installed_catalog(library).items():
        member = construct.library_member(library, directory)
        package = construct.bundled_package(name, directory, member, library_id,
                                            core_id, default_id, blake3_digest)
        row = ocreq_package_row(package)
        catalog.extend(deployment_record(row))
    call = (b"self.run(self.console.remaining_input, " + epsilon_literal(deployment_record(image))
            + b", " + epsilon_literal(catalog) + b");")
    if verified_request is not None:
        marker = b'let approved: @[u8] = "";'
        if entry.count(marker) != 1:
            raise SystemExit("Expected one standalone invocation hook")
        subject_size, = struct.unpack_from("<I", verified_request, 8)
        invocation = verified_request[16 + subject_size:]
        entry = entry.replace(marker, b"let approved: @[u8] = " + epsilon_literal(invocation) + b";")
    return entry.replace(hook, call), image


def fixed_point_request(path, expected_digest):
    # Check both extents before allocating or hashing the body. Probe for
    # trailing data even when the declared frame fills both provisions.
    with path.open("rb") as stream:
        header = stream.read(16)
        if len(header) != 16 or header[:8] != b"OCREQ\x01\x00\x00":
            raise SystemExit("Expected OCREQ V1 header")
        subject_size, invocation_size = struct.unpack_from("<II", header, 8)
        if subject_size > OCREQ_SUBJECT_LIMIT or invocation_size > OCREQ_INVOCATION_LIMIT:
            raise SystemExit("Compiler request exceeds section capacity")
        size = subject_size + invocation_size
        body = stream.read(size + 1)
        if len(body) != size:
            raise SystemExit("Truncated compiler request or trailing bytes")
    subject = memoryview(body)[:subject_size]
    if body[subject_size:] != alpha_invocation(subject):
        raise SystemExit("Expected canonical Alpha OCREQ V1 request")
    request = header + body
    if hashlib.sha256(request).hexdigest() != expected_digest:
        raise SystemExit("Compiler request SHA-256 differs from the supplied pin")
    return request


# The profile-2 receipt counts the customer length word, customer and stdin.
# The interpreted Gamma host also has room for the receipt at this boundary.
def fixed_point_evaluator(input_bytes):
    if input_bytes <= 128 << 20:
        return "interpreted"
    if input_bytes > 192 << 20:
        raise SystemExit("Epsilon customer and request exceed the 192 MiB deployment input limit")
    if sys.platform != "linux" or platform.machine() != "x86_64":
        raise SystemExit("Fixed-point inputs over 128 MiB require the Linux x86-64 deployment evaluator")
    return "linux-live"


def evaluate_deployment(directory, receipt, payload, limit):
    """Publish the verified Epsilon receipt using the cold Linux input profile."""
    bootstrap = Path(__file__).resolve().parents[2]
    independent = bootstrap / "independent"
    with tempfile.TemporaryDirectory(dir=directory) as scratch:
        work = Path(scratch)
        source = work / "receipt.gamma"
        source.write_bytes(receipt)
        cold, image, evaluator = work / "cold", work / "image", work / "evaluator"
        steps = (
            ("Cold Linux Gamma compiler", [bootstrap / "linux_x86_64/bootstrap", "--live-pairs",
                                           bootstrap.parents[1], cold]),
            ("Linux deployment compiler", [sys.executable, independent / "native/linux_image_compiler.py",
                                           cold, image]),
            ("Epsilon execution receipt", [sys.executable, independent / "epsilon/deployment_compiler.py",
                                           image, evaluator, "--application", source, "--full-input"]),
        )
        for label, command in steps:
            code, output, errors = run(command, b"", limit, label, "no compiler judgment")
            if code or errors:
                raise SystemExit(f"{label} failed ({code}), {output[-160:]!r}, {errors[-320:]!r}")
        code, output, errors = run([evaluator / "deployed"], payload, limit,
                                   "Omega source to Alpha tape (Linux deployment)", "no compiler judgment")
        if code or errors:
            raise SystemExit(f"Deployment evaluator failure {code}, {output[:40].hex()}, {errors[:120]!r}")
        return output


def verify_packed_delta(directory, result):
    """Derive the subject compiler and its adapter from the gate's pinned inputs."""
    original = sys.path.copy()
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    try:
        from independent.delta.delta_literal_compiler import select_source
    finally:
        sys.path[:] = original

    compiler, support = select_source((directory / "delta_compiler.gamma").read_bytes(),
                                      (directory / "support.bin").read_bytes(), compact_ropes=True)
    for name, expected in (("packed-delta.gamma", compiler), ("packed-support.bin", support)):
        if (result / name).read_bytes() != expected:
            raise SystemExit(f"Compiled route diverged from the deployment selection for {name}")


def compiled_observation(directory, customer, stdin, limit):
    """Use the cold mixed route. Only the final observation crosses into the gate."""
    if sys.platform != "linux" or platform.machine() != "x86_64":
        raise SystemExit("Compiled fixed-point execution requires Linux x86-64")
    if len(stdin) > 192 << 20:
        raise SystemExit("Compiler request and installed core exceed the 192 MiB deployment input limit")
    route = Path(__file__).resolve().parents[2] / "route.py"
    with tempfile.TemporaryDirectory(dir=directory) as scratch:
        work = Path(scratch)
        source, sealed, result = work / "customer.epsilon", work / "input.bin", work / "route"
        source.write_bytes(customer)
        sealed.write_bytes(stdin)
        command = [sys.executable, route, result, "--gamma", "native", "--delta", "native",
                   "--epsilon", "native", "--live-pairs", "--full-input",
                   "--source", source, "--stdin", sealed, "--seconds", str(limit)]
        status, output, errors = run(command, b"", limit, "Compiled D on Linux", "no compiler judgment")
        if status or errors:
            raise SystemExit(f"Compiled route failed ({status}), {output[-300:]!r}, {errors[-300:]!r}")
        for artifact, pin in (("delta.gamma", "delta_compiler.gamma"), ("support.bin", "support.bin"),
                              ("epsilon.delta", "epsilon_compiler.delta")):
            if (result / artifact).read_bytes() != (directory / pin).read_bytes():
                raise SystemExit(f"Compiled route diverged from the gate input for {artifact}")
        verify_packed_delta(directory, result)
        observation = (result / "guest.eeout").read_bytes()
        report = json.loads((result / "result.json").read_text())
        if (report.get("result") != "observed" or report.get("deployment_input_limit") != 192 << 20
                or report.get("source_sha256") != hashlib.sha256(customer).hexdigest()
                or report.get("stdin_sha256") != hashlib.sha256(stdin).hexdigest()
                or report.get("observation_sha256") != hashlib.sha256(observation).hexdigest()):
            raise SystemExit("Compiled route did not observe the requested deployment")
        return observation


def verify_fixed_point(directory, request, omega0, customer, limit, evaluator="interpreted", core=b""):
    """Publish both generations together only after omega reproduces itself."""
    destination = directory / "fixed-point"
    if not omega0 or omega0.startswith(b"\xffOCOUT"):
        raise SystemExit("D did not emit an Alpha compiler tape")
    if destination.exists():
        raise SystemExit(f"Use a fresh build directory to preserve {destination}")

    def record(data):
        return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}

    with tempfile.TemporaryDirectory(dir=directory) as scratch:
        work = Path(scratch)

        def rebuild(name, tape):
            (work / "program.tape").write_bytes(tape)
            code, output, errors = run(
                ["sh", str(Path(__file__).with_name("execute.sh")), str(work)],
                request, limit, name, "compiler rebuild did not finish")
            if code or errors or not output or output.startswith(b"\xffOCOUT"):
                raise SystemExit(f"{name} rebuild failed: status {code}, "
                                 f"stdout {output[:40].hex()}, stderr {errors[:120]!r}")
            return output

        omega = rebuild("omega0", omega0)
        rebuilt = rebuild("omega", omega)
        if rebuilt != omega:
            raise SystemExit(f"Omega fixed point differs: {record(omega)} vs {record(rebuilt)}")
        bundle = work / "verified"
        bundle.mkdir()
        artifacts = {"compiler.ocreq": request, "omega0_compiler_bytecode.tape": omega0,
                     "omega_compiler_bytecode.tape": omega}
        for name, data in artifacts.items():
            (bundle / name).write_bytes(data)
        manifest = {
            "profile": "OCREQ V1 alpha_bootstrap construction fixed point",
            "alpha_seed": os.environ["ALPHA_SEED"], "alpha_seed_sha256": os.environ["ALPHA_SEED_SHA256"],
            "evaluator": evaluator, "customer": record(customer), "core_image": record(core),
            "rebuild_timeout_seconds": limit,
            "artifacts": {name: record(data) for name, data in artifacts.items()},
            "omega_rebuild": record(rebuilt),
            "assumptions": "Caller selects the compiler subject. execute.sh stamps the audited host Alpha seed.",
        }
        (bundle / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
        bundle.rename(destination)
    print(f"PASS: omega reproduced its tape for the pinned request in {destination}")


def main():
    arguments = argparse.ArgumentParser()
    arguments.add_argument("directory", type=Path)
    arguments.add_argument("adapter", type=Path)
    arguments.add_argument("--fixed-point-request", type=Path, metavar="OCREQ")
    arguments.add_argument("--request-sha256")
    arguments.add_argument("--compiled", action="store_true",
                           help="compile D through the native Linux route for --fixed-point-request")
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
    fixed = options.fixed_point_request
    if options.compiled and not fixed:
        arguments.error("--compiled requires --fixed-point-request")
    if (fixed is None) != (options.request_sha256 is None):
        arguments.error("--fixed-point-request and --request-sha256 must be supplied together")
    if fixed and (controls or options.diagnostic or options.source or options.expect is not None
                  or options.expect_compile or options.identity):
        arguments.error("fixed-point verification requires the executing OCREQ compiler route")
    if fixed and not (os.environ.get("ALPHA_SEED") and os.environ.get("ALPHA_SEED_SHA256")):
        arguments.error("run fixed-point verification through run.sh with the audited seed")
    if fixed and (directory / "fixed-point").exists():
        arguments.error("use a fresh OMEGA_EXECUTABLE_BUILD_DIR for fixed-point verification")
    source = b"" if controls or fixed else (options.source or gate / "program.omg").read_bytes()
    limit = env_seconds("OMEGA_EXECUTABLE_OBSERVATION_SECONDS", "14400")
    adapter = options.adapter.read_bytes()
    compiler, epsilon = require_rung_identities(directory, adapter)
    delta_compiler = (directory / "delta_compiler.gamma").read_bytes()
    require_identity("Delta compiler", delta_compiler, 153076,
                     "44e0b1624e481806d63ce11566e52e884bee9ff78341d701aaf958c915e6eb51")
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
    image = b""
    if fixed:
        approved_request = fixed_point_request(fixed, options.request_sha256)
        entry, image = core_deployment(entry, Path(__file__).resolve().parents[4], approved_request)
        print(f"Core image: {len(image)} bytes, sha256 {hashlib.sha256(image).hexdigest()}", flush=True)
    customer = compiler + entry
    print(f"Compiler customer: {len(customer)} bytes, sha256 {hashlib.sha256(customer).hexdigest()}", flush=True)
    # By default the gate assembles an OCREQ V1 frame
    # whose subject carries one application package snapshotting the source
    # file, and whose invocation selects the alpha_bootstrap_tape product on
    # the alpha_bootstrap profile with the BLAKE3 subject commitment bound.
    # --ocreq is the explicit spelling of that default route; --diagnostic
    # keeps the raw-source adapter lane for refusal coverage.
    request_route = options.ocreq or not (controls or options.diagnostic)
    if request_route:
        if fixed:
            sealed_input = approved_request
        else:
            print(f"Omega source: {len(source)} bytes, sha256 {hashlib.sha256(source).hexdigest()}", flush=True)
            snapshot_path = options.source.name.encode() if options.source else b"program.omg"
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
    if options.compiled:
        evaluator = "compiled-linux-live"
        observation = compiled_observation(directory, customer, sealed_input + image, limit)
    else:
        evaluator = fixed_point_evaluator(4 + len(customer) + len(sealed_input) + len(image)) if fixed else "interpreted"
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
        payload = struct.pack("<I", len(customer)) + customer + sealed_input + image
        if evaluator == "linux-live":
            observation = evaluate_deployment(directory, receipt, payload, limit)
        else:
            observation = evaluate(directory, receipt, payload, limit, "Omega source to Alpha tape", "no compiler judgment")
        del payload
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
    if fixed:
        verify_fixed_point(directory, sealed_input, tape, customer, limit, evaluator, image)
        return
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
