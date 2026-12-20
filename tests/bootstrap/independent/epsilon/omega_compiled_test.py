#!/usr/bin/env python3
"""Compile the full Omega bootstrap compiler (OCREQ V1) through Profile-2 Epsilon->Delta->native.

Validates byte-exact agreement with the interpreted Epsilon evaluator on
program.omg (emitting the 50-byte Alpha tape exiting 42) and positive/negative
controls (return-43, malformed requests, syntax error, and type error).
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import runpy
import struct
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[4]
FIXTURES = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "tests/bootstrap"))
from conformance.vectors import epsilon_request, ocreq_multifile_cases, ocreq_request

COMP_SPEC = importlib.util.spec_from_file_location("epsilon_composition", FIXTURES / "composition.py")
composition = importlib.util.module_from_spec(COMP_SPEC)
COMP_SPEC.loader.exec_module(composition)


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def check_refusal(label, observation):
    # Epsilon wraps the exit status in five bytes. Unassigned compiler
    # diagnostics have no wire code and must leave the output empty.
    assert observation[:5] in (b"\x00\x01\x00\x00\x00", b"\x00\x02\x00\x00\x00"), label
    if label == "installed-stream-without-grant":
        assert observation == b"\0\1\0\0\0", (label, observation[:40].hex())
    frame = observation[5:]
    if label.startswith("refuse-local-build-"):
        assert frame, label
    if frame:
        assert frame[:8] == b"\xffOCOUT\x01\x00", (label, frame[:40].hex())
        assert frame[8] == observation[1], label
        assert len(frame) == (48 if frame[9] == 4 else 40), label


def installed_controls(closure, evaluator):
    """Use the fixed-point gate's deployment with a small, independent catalog."""
    from independent import construct

    bootstrap = ROOT / "tests/bootstrap"
    original = sys.path.copy()
    try:
        deploy = runpy.run_path(bootstrap / "interpreted/omega-executable/gate.py")["core_deployment"]
    finally:
        sys.path[:] = original
    entry = (bootstrap / "conformance/omega/main_ocreq.epsilon").read_bytes()
    with tempfile.TemporaryDirectory() as scratch:
        root = Path(scratch)
        library = root / "source/library"
        for name in ("core/defaults/build.omg", "core/alpha_primitives.omg", "core/types/never.omg", "core/authority/process_authority.omg",
                     "core/process/process_exit.omg", "core/process/process_exit_native.omg",
                     "system/arguments/arguments.omg", "system/process_exit/process_exit.omg"):
            dest = library / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes((ROOT / "source/library" / name).read_bytes())
        (library / "packages.tsv").write_bytes(b"system\tsystem\n")
        provider = library / "system/clock.omg"
        provider.write_bytes(
            b'public boundary trait Clock{machine now()->u8 reaches none;machine reset() reaches none;}'
            b'public First satisfies Clock{machine reset() reaches none{}machine now()->u8 reaches none{43}}'
            b'public machine read()->u8 reaches none{Clock::now()}')
        # Check stream operations even when the entry uses only the clock.
        (library / "system/streams.omg").write_bytes(
            b'use {omega}/language/core/authority/process_authority.omg as process;'
            b'use {omega}/language/core/alpha_primitives.omg as alpha;'
            b'public boundary trait Streams {'
            b'machine read()->i32 reaches |process|::StandardInput blocks?;'
            b'machine write(byte:u8) reaches |process|::StandardOutput;}'
            b'public Native satisfies Streams {'
            b'machine read()->i32 reaches |process|::StandardInput blocks? {'
            b'blocks? |alpha|::AlphaConsoleReadBytePrimitive()}'
            b'machine write(byte:u8) reaches |process|::StandardOutput {'
            b'|alpha|::AlphaConsoleWriteBytePrimitive(byte);}}')
        supplier = library / "system/build.omg"
        # Only the provider imports the core primitive. The Build selects
        # its implementation without pulling in that private dependency.
        supplier.write_bytes(
            b'use clock.omg;use streams.omg;use arguments/arguments.omg;'
            b'use {omega}/language/core/process/process_exit.omg as slot;'
            b'use process_exit/process_exit.omg as native;'
            b'machine build(builder:@mutable BuildPlan){builder.product=BuildProduct::Package{name:"system"};'
            b'Build::select_provider::<|arguments|::CommandLine,|arguments|::EmptyCommandLine>(builder,alpha_bootstrap);'
            b'Build::select_provider::<|arguments|::ProcessEnvironmentReader,'
            b'|arguments|::UnsupportedProcessEnvironment>(builder,alpha_bootstrap);'
            b'Build::select_provider::<|streams|::Streams,|streams|::Native>(builder,alpha_bootstrap);'
            b'Build::select_provider::<|clock|::Clock,|clock|::First>(builder,alpha_bootstrap);'
            b'Build::select_provider::<|slot|::ProcessExit,|native|::NativeProcessExit>(builder,alpha_bootstrap);}')
        driver, image = deploy(entry, root)
        packages = [("app", "app", 0), ("system", "source/library/system", 2), ("core", "source/library/core", 1)]
        app = (b'use main.omg as program; use {omega}/build/dependency.omg;'
               b'machine build(builder:@mutable BuildPlan){builder.product=BuildProduct::Application{name:"app"};'
               b'_ = Build::dependency(builder,|dependency|::from_source(Source::Bundled{name:"system"}));'
               b'Build::bind(builder,alpha_bootstrap::ProgramEntry,|program|::entry_start);}')

        def capture(program):
            installed = construct.installed_library(root, None)
            sources = [(0, "main.omg", program)]
            builds = [(0, "build.omg", app)]
            for path, data in construct.installed_core(installed, b"core"):
                rows = builds if str(path) == "defaults/build.omg" else sources
                rows.append((2, str(path), data))
            request, _ = construct.alpha_capture(packages, [(0, 1, "system")], sources, builds, [], installed)
            return epsilon_request(evaluator, closure + driver, request + image)

        pure = b'public machine entry_start()->u8 {42}'
        effect = (b'use {omega}/language/core/process/process_exit.omg as slot;'
                  b'public machine entry_start() reaches |slot|::ProcessExit {'
                  b'|slot|::ProcessExit::exit_process(-257i32);}')
        yield "installed-selection", capture(pure), 42
        caller = b'use {system}/clock.omg;public machine entry_start()->u8 reaches none{|clock|::read()}'
        yield "installed-provider-call", capture(caller), 43
        yield "installed-selection-without-domain", capture(effect), None
        writer = (b'use {system}/streams.omg;use {omega}/language/core/authority/process_authority.omg as process;'
                  b'public machine entry_start() reaches |process|::StandardOutput {relay();}'
                  b'machine relay() reaches |process|::StandardOutput {|streams|::Streams::write(65u8);}')
        yield "installed-stream-without-grant", capture(writer), None
        # Recapture a valid subject while leaving the embedding unchanged.
        supplier.write_bytes(supplier.read_bytes() + b" ")
        yield "unrecognized-system-row", capture(pure), None

        # Even a catalog match obligates the uncalled members.
        provider.write_bytes(provider.read_bytes().replace(b"none{}", b"none{unknown()}"))
        driver, image = deploy(entry, root)
        yield "installed-provider-invalid-member", capture(pure), None


def run(work, vm, producer, realize, seconds):
    work = Path(work) / "compiled-omega"
    work.mkdir(parents=True, exist_ok=True)
    exe_ext = ".exe" if os.name == "nt" else ""
    delta_exe = work.parent / ("delta" + exe_ext)
    support = (work.parent / "support.bin").read_bytes()

    def observe(executable, payload=b""):
        status, output = vm.execute(executable, payload, seconds)
        assert status == 0, (str(executable), status, output[:80])
        return output

    def compile_delta_p2(source, name):
        request = vm.delta_request(source, support, profile=2)
        (work / f"{name}.delta").write_bytes(source)
        (work / f"{name}.request").write_bytes(request)
        t0 = time.monotonic()
        receipt = observe(delta_exe, request)
        dt_delta = time.monotonic() - t0
        (work / f"{name}.gamma").write_bytes(receipt)
        t1 = time.monotonic()
        executable = vm.compile_program(work, receipt, name, compiler=producer, realize=realize)
        dt_gamma = time.monotonic() - t1
        return executable, receipt, dt_delta, dt_gamma

    # Stage 1: Construct Profile-2 Epsilon-to-Delta compiler.
    evaluator_delta = vm.pack("bootstrap/epsilon/interpreter/epsilon_compiler.delta.sources",
                              work / "evaluator.delta")
    compiler_src = composition.compiler_source(evaluator_delta)
    ep_compiler, ep_gamma, dt_c_delta, dt_c_gamma = compile_delta_p2(compiler_src, "epsilon-compiler-p2")

    # Stage 2: Compile full omega_compiler.epsilon + main_ocreq.epsilon.
    closure = vm.pack("bootstrap/omega/compiler/omega_compiler.epsilon.sources",
                      work / "bootstrap-compiler.epsilon")
    gate = ROOT / "tests/bootstrap/conformance/omega"
    source = closure + (gate / "main_ocreq.epsilon").read_bytes()
    (work / "omega-ocreq.epsilon").write_bytes(source)

    t0 = time.monotonic()
    observation = observe(ep_compiler, source)
    dt_ep = time.monotonic() - t0
    (work / "omega-ocreq.observation").write_bytes(observation)
    module, runtime = composition.decode_module(observation)
    assert runtime == "storage", runtime

    # Stage 3 & 4: Link storage runtime, compile through Delta(Profile 2) and native Gamma.
    linked = composition.program_source(module, runtime=runtime)
    def_count = len(re.findall(rb"\(def [^\s(]+", linked))
    omega_exe, omega_gamma, dt_o_delta, dt_o_gamma = compile_delta_p2(linked, "omega-ocreq")
    image_bytes = omega_exe.read_bytes()

    # Stage 5: Execute compiled native Omega compiler on OCREQ V1 program.omg and controls.
    valid_req = ocreq_request((gate / "program.omg").read_bytes(), b"program.omg")
    t0 = time.monotonic()
    actual_obs = observe(omega_exe, valid_req)
    dt_run = time.monotonic() - t0
    assert actual_obs[:5] == bytes(5) and len(actual_obs) > 5, actual_obs[:40].hex()
    tape = actual_obs[5:]
    (work / "omega-ocreq.tape").write_bytes(tape)
    vm.stamp(work / "omega-ocreq.tape", work / "omega-program")
    expected_exit = int((gate / "expected.txt").read_text())
    assert vm.execute(work / "omega-program", timeout=seconds) == (expected_exit, b"")

    # Compare byte-for-byte with the fresh interpreted native Epsilon evaluator on program.omg.
    evaluator_p2 = work.parent / ("epsilon-p2" + exe_ext)
    evaluator_exe = evaluator_p2 if evaluator_p2.exists() else work.parent / ("epsilon" + exe_ext)
    ref_obs = observe(evaluator_exe, epsilon_request(evaluator_delta, source, valid_req))
    assert actual_obs == ref_obs, ("program.omg mismatch", actual_obs.hex(), ref_obs.hex())

    # Positive & negative controls (no partial publication on refusal).
    controls = [
        ("empty", b"", None),
        ("truncated-header", valid_req[:4], None),
        ("bad-magic", b"X" + valid_req[1:], None),
        ("trailing-byte", valid_req + b"\x00", None),
        ("bad-program-type", ocreq_request(b"machine main() -> u8 { true }\n", b"program.omg"), None),
        ("syntax-error", ocreq_request(b"machine main( -> u8 { 42 }\n", b"program.omg"), None),
        ("return-43", ocreq_request(b"machine main() -> u8 { 43 }\n", b"program.omg"), 43),
        *ocreq_multifile_cases(),
    ]
    control_reports = []
    # The native image above has a bare entry. Run the deployment-bound
    # controls through the same Epsilon evaluator used for the comparison.
    cases = [(omega_exe, *case) for case in controls]
    cases.extend((evaluator_exe, *case) for case in installed_controls(closure, evaluator_delta))
    for executable, label, payload, expected_guest_exit in cases:
        t0 = time.monotonic()
        obs = observe(executable, payload)
        dt_ctrl = time.monotonic() - t0
        if expected_guest_exit is not None:
            assert obs[:5] == bytes(5) and len(obs) > 5, (label, obs[:40].hex())
            tape_path = work / f"control-{label}.tape"
            prog_path = work / f"control-{label}"
            tape_path.write_bytes(obs[5:])
            vm.stamp(tape_path, prog_path)
            assert vm.execute(prog_path, timeout=seconds) == (expected_guest_exit, b""), label
        else:
            check_refusal(label, obs)
        control_reports.append({"name": label, "elapsed_seconds": round(dt_ctrl, 4),
                                "output": identity(obs)})

    report = {
        "source": identity(source),
        "epsilon_compiler_p2_image": identity(ep_compiler.read_bytes()),
        "linked_delta": identity(linked),
        "linked_delta_defs": def_count,
        "omega_gamma": identity(omega_gamma),
        "omega_native_image": identity(image_bytes),
        "omega_tape": identity(tape),
        "timings_seconds": {
            "epsilon_compiler_delta": round(dt_c_delta, 3),
            "epsilon_compiler_gamma": round(dt_c_gamma, 3),
            "epsilon_to_delta": round(dt_ep, 3),
            "delta_to_gamma": round(dt_o_delta, 3),
            "gamma_to_native": round(dt_o_gamma, 3),
            "program_omg_run": round(dt_run, 4),
        },
        "controls": control_reports,
    }
    (work / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(
        f"Compiled Omega customer: {len(source)} Epsilon B -> {len(linked)} Delta B ({def_count} defs, {dt_ep:.3f}s)"
        f" -> {len(omega_gamma)} Gamma B ({dt_o_delta:.3f}s) -> {len(image_bytes)} native B ({dt_o_gamma:.3f}s);"
        f" program.omg {len(tape)} Alpha B -> exit {expected_exit} in {dt_run:.4f}s (byte-exact with evaluator);"
        f" {len(cases)} controls passed",
        flush=True,
    )
    return report
