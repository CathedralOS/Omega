#!/usr/bin/env python3
"""Construct a direct native Gamma compiler and its actual compiler customer.

The default route constructs through the audited Alpha/admitted Beta seed.
--accelerated explicitly adds the Python Gamma producer during development.
The test harness joins source bytes, frames requests, and records the resulting
process observations. Generated successor executables need no Alpha seed.
"""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import struct
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/bootstrap"))
import compiled as vm

NATIVE_TARGET = vm.native_target()


def maxrss_kib():
    if os.name == "nt":
        return None
    import resource
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return rss // 1024 if platform.system() == "Darwin" else rss


def source(native):
    if not native:
        return vm.gamma_backend_source("alpha")
    if NATIVE_TARGET is None:
        raise RuntimeError(f"unsupported native host {(platform.system(), platform.machine())}")
    return vm.gamma_backend_source(NATIVE_TARGET)


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def realize(artifact, executable):
    data = artifact.read_bytes()
    if NATIVE_TARGET == "windows":
        if (len(data) < 0x60 or data[:2] != b"MZ"
                or data[0x40:0x46] != b"PE\x00\x00\x64\x86"
                or data[0x58:0x5a] != b"\x0b\x02"):
            raise AssertionError("native compiler failed to produce PE32+ x86-64")
        tmp = executable.with_name(executable.name + ".tmp")
        tmp.write_bytes(data)
        for attempt in range(20):
            try:
                tmp.replace(executable)
                return
            except PermissionError:
                if attempt == 19:
                    raise
                time.sleep(0.05)
    elif NATIVE_TARGET in ("macos", "macos-x64"):
        magic = b"\xcf\xfa\xed\xfe\x0c\x00\x00\x01" if NATIVE_TARGET == "macos" else b"\xcf\xfa\xed\xfe\x07\x00\x00\x01"
        arch = "Mach-O ARM64" if NATIVE_TARGET == "macos" else "Mach-O x86-64"
        if len(data) < 0x100 or data[:8] != magic:
            raise AssertionError(f"native compiler failed to produce {arch}")
        shutil.copyfile(artifact, executable)
        executable.chmod(0o755)
        subprocess.run(["codesign", "-f", "-s", "-", "-i", "gamma", str(executable)],
                       check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    else:
        if data[:7] != b"\x7fELF\x02\x01\x01":
            raise AssertionError("native compiler failed to produce ELF64 little endian")
        shutil.copyfile(artifact, executable)
        executable.chmod(0o755)


def _run_windows_invalid_handle(executable, *, bad_in, bad_out, seconds):
    k32 = ctypes.windll.kernel32

    class STARTUPINFOW(ctypes.Structure):
        _fields_ = [
            ("cb", ctypes.c_uint32), ("lpReserved", ctypes.c_wchar_p),
            ("lpDesktop", ctypes.c_wchar_p), ("lpTitle", ctypes.c_wchar_p),
            ("dwX", ctypes.c_uint32), ("dwY", ctypes.c_uint32),
            ("dwXSize", ctypes.c_uint32), ("dwYSize", ctypes.c_uint32),
            ("dwXCountChars", ctypes.c_uint32), ("dwYCountChars", ctypes.c_uint32),
            ("dwFillAttribute", ctypes.c_uint32), ("dwFlags", ctypes.c_uint32),
            ("wShowWindow", ctypes.c_uint16), ("cbReserved2", ctypes.c_uint16),
            ("lpReserved2", ctypes.c_void_p), ("hStdInput", ctypes.c_void_p),
            ("hStdOutput", ctypes.c_void_p), ("hStdError", ctypes.c_void_p),
        ]

    class PROCESS_INFORMATION(ctypes.Structure):
        _fields_ = [
            ("hProcess", ctypes.c_void_p), ("hThread", ctypes.c_void_p),
            ("dwProcessId", ctypes.c_uint32), ("dwThreadId", ctypes.c_uint32),
        ]

    nul_in = k32.CreateFileW("NUL", 0x80000000, 3, None, 3, 0, None)
    nul_out = k32.CreateFileW("NUL", 0x40000000, 3, None, 3, 0, None)
    k32.SetHandleInformation(nul_in, 1, 1)
    k32.SetHandleInformation(nul_out, 1, 1)
    si = STARTUPINFOW()
    si.cb = ctypes.sizeof(si)
    si.dwFlags = 0x00000100  # STARTF_USESTDHANDLES
    si.hStdInput = ctypes.c_void_p(-1) if bad_in else nul_in
    si.hStdOutput = ctypes.c_void_p(-1) if bad_out else nul_out
    si.hStdError = nul_out
    pi = PROCESS_INFORMATION()
    ok = k32.CreateProcessW(str(executable), None, None, None, True, 0, None, None,
                            ctypes.byref(si), ctypes.byref(pi))
    assert ok, ctypes.GetLastError()
    timeout_ms = 0xFFFFFFFF if seconds is None else int(seconds * 1000)
    wait = k32.WaitForSingleObject(pi.hProcess, timeout_ms)
    assert wait == 0, ("wait", wait)
    exit_code = ctypes.c_uint32()
    k32.GetExitCodeProcess(pi.hProcess, ctypes.byref(exit_code))
    for handle in (pi.hProcess, pi.hThread, nul_in, nul_out):
        k32.CloseHandle(handle)
    return exit_code.value


def boundaries(work, native_source, compiler, seconds):
    """Private-profile mutations exercise limits; they are not construction edges."""
    tiny_source = b"(def main () Int 42)"
    tiny = vm.compile_program(work, tiny_source, "boundary", compiler=compiler,
                              realize=realize)
    tiny_artifact = work / ("boundary" + vm.native_extension())
    tiny_bytes = tiny_artifact.read_bytes()
    if NATIVE_TARGET == "windows":
        # PE32+ .text VirtualSize at 0x1a0 equals 848-byte startup plus code_size.
        code_size = struct.unpack_from("<I", tiny_bytes, 0x1a0)[0] - 848
        marker = b"(def i_limit () Int 134215857)"
    elif NATIVE_TARGET in ("macos", "macos-x64"):
        # Mach-O __text.size at 0xd8 equals 80-byte startup plus code_size.
        code_size = struct.unpack_from("<Q", tiny_bytes, 0xd8)[0] - 80
        marker = b"(def i_limit () Int 134213553)"
    else:
        # Linux realization has a 128-byte ELF header and an 88-byte startup.
        code_size = len(tiny_bytes) - 216
        marker = b"(def i_limit () Int 134217513)"
    assert native_source.count(marker) == 1
    for limit, succeeds in ((code_size, False), (code_size + 1, True)):
        profile_source = native_source.replace(marker,
            f"(def i_limit () Int {limit})".encode("ascii"))
        profile = vm.compile_program(work, profile_source, f"capacity-{limit}",
                                     compiler=compiler, realize=realize)
        status, artifact = vm.execute(profile, tiny_source, seconds)
        if succeeds:
            assert status == 0 and artifact == tiny_bytes, ("capacity adjacent", status)
        else:
            assert status == 254 and artifact == b"", ("capacity incomplete", status)

    if NATIVE_TARGET == "windows":
        assert _run_windows_invalid_handle(tiny, bad_in=False, bad_out=False, seconds=seconds) == 0
        assert _run_windows_invalid_handle(tiny, bad_in=True, bad_out=False, seconds=seconds) == 3
        assert _run_windows_invalid_handle(tiny, bad_in=False, bad_out=True, seconds=seconds) == 3
        print("native boundaries: exact/adjacent image capacity and read/write handle failures", flush=True)
        return 4

    import resource

    def mapping_limit():
        resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))

    checks = [("read", lambda: os.close(0)), ("write", lambda: os.close(1))]
    if NATIVE_TARGET not in ("macos", "macos-x64"):
        checks.insert(0, ("mmap", mapping_limit))
    for label, before in checks:
        result = subprocess.run([str(tiny)], input=b"", capture_output=True,
                                timeout=seconds, preexec_fn=before)
        assert (result.returncode, result.stdout, result.stderr) == (3, b"", b""), label
    if NATIVE_TARGET in ("macos", "macos-x64"):
        print("native boundaries: exact/adjacent image capacity and read/write failures", flush=True)
        return 4
    print("native boundaries: exact/adjacent image capacity and mmap/read/write failures", flush=True)
    return 5


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--accelerated", action="store_true")
    parser.add_argument("--seed-compiler", type=Path,
                        help="pre-materialized native compiler0 image (required on hosts without an audited Alpha seed, such as macOS x86-64)")
    vm.add_invocation_budget(parser)
    args = parser.parse_args()
    if NATIVE_TARGET is None:
        parser.error("native construction currently requires Linux x86-64, macOS ARM64, macOS x86-64, or Windows x86-64")
    has_alpha_seed = vm.alpha_seed_executable()
    if not has_alpha_seed:
        if args.accelerated:
            parser.error("--accelerated requires a host with an executable audited Alpha seed")
        if args.seed_compiler is None:
            parser.error("hosts without an audited Alpha seed (such as macOS x86-64) require --seed-compiler <path>")
        mode = "seed-compiler"
    else:
        mode = "accelerated" if args.accelerated else "reference"
    ext = vm.native_extension()
    work_suffix = "accelerated" if args.accelerated else "reference"
    work = ROOT / "build" / ("independent-native-" + work_suffix)
    work.mkdir(parents=True, exist_ok=True)
    if has_alpha_seed:
        vm.reconstruct(work, seconds=args.seconds)
        evaluator = work / "reference"
    else:
        evaluator = None
    native_source = source(True)
    alpha_source = source(False)
    (work / "compiler.gamma").write_bytes(native_source)
    (work / "alpha-compiler.gamma").write_bytes(alpha_source)
    request = vm.gamma_request(native_source, native_source)
    (work / "construction.request").write_bytes(request)
    started = time.monotonic()
    if args.seed_compiler is not None:
        native = args.seed_compiler.read_bytes()
        status = 0 if native else 1
    elif args.accelerated:
        sys.path.insert(0, str(ROOT / "tests/bootstrap/compiled_vm"))
        import gamma
        sys.setrecursionlimit(4096)
        development = vm.compile_program(work, native_source, "development", compiler=gamma.Compiler)
        status, native = vm.execute(development, native_source, args.seconds)
    else:
        status, native = vm.execute(work / "reference", request, args.seconds)
    assert status == 0, ("native compiler construction", status, len(native))
    (work / ("compiler0" + ext)).write_bytes(native)
    realize(work / ("compiler0" + ext), work / "compiler0")
    elapsed = time.monotonic() - started
    print(f"{mode} compiler0: {identity(native)}; {elapsed:.3f}s", flush=True)
    for generation in (1, 2):
        status, rebuilt = vm.execute(work / f"compiler{generation-1}",
                                     native_source, args.seconds)
        assert status == 0 and rebuilt == native, ("native rebuild", generation, status)
        (work / (f"compiler{generation}" + ext)).write_bytes(rebuilt)
        realize(work / (f"compiler{generation}" + ext), work / f"compiler{generation}")
    print("native compiler0 = compiler1 = compiler2: byte-exact", flush=True)

    class NativeCompiler:
        def __init__(self, subject):
            self.subject = subject

        def compile(self):
            status, result = vm.execute(work / "compiler2", self.subject, args.seconds)
            if status:
                assert result == b"" and status == 249, ("source refusal", status, len(result))
                raise vm.Invalid("Gamma source compiler rejected malformed source")
            return result

    native_accepted, native_rejected = vm.controls(work, evaluator, compiler=NativeCompiler,
                                                   realize=realize, seconds=args.seconds)
    vm.call_depth_controls(work, NativeCompiler, args.seconds, realize=realize)
    boundary_controls = boundaries(work, native_source, NativeCompiler, args.seconds)
    # The existing Alpha compiler is a real source-transforming successor. It
    # is compiled as written, not replaced by a source hash or precomputed tape.
    customer = vm.compile_program(work, alpha_source, "alpha-compiler",
                                 compiler=NativeCompiler, realize=realize)
    status, alpha_tape = vm.execute(customer, alpha_source, args.seconds)
    assert status == 0 and len(alpha_tape) > 0, ("actual Alpha compiler customer", status)
    (work / "alpha-compiler.tape").write_bytes(alpha_tape)

    class AlphaCompiler:
        def __init__(self, subject):
            self.subject = subject

        def compile(self):
            status, result = vm.execute(customer, self.subject, args.seconds)
            if status:
                assert result == b"" and status == 249, ("Alpha customer refusal", status)
                raise vm.Invalid("Gamma source compiler rejected malformed source")
            return result

    if has_alpha_seed:
        vm.stamp(work / "alpha-compiler.tape", work / "alpha-compiler-vm")
        status, rebuilt_tape = vm.execute(work / "alpha-compiler-vm", alpha_source, args.seconds)
        assert status == 0 and rebuilt_tape == alpha_tape, ("cross-target compiler rebuild", status)
        accepted, rejected = vm.controls(work, evaluator, compiler=AlphaCompiler, seconds=args.seconds)
    else:
        smoke_tape = work / "alpha-smoke.tape"
        smoke_tape.write_bytes(AlphaCompiler(b"(def main () Int 42)").compile())
        assert vm.execute_alpha_tape(smoke_tape, timeout=args.seconds) == (0, b"*")
        for invalid_source in vm.INVALID_GAMMA:
            try:
                AlphaCompiler(invalid_source).compile()
            except vm.Invalid:
                pass
            else:
                raise AssertionError(("invalid source compiled by Alpha customer", invalid_source))
        accepted, rejected = native_accepted, native_rejected
    report = {"mode": mode, "target": NATIVE_TARGET, "compiler_source": identity(native_source),
              "compiler_elf": identity(native), "construction_seconds": elapsed,
              "alpha_customer_source": identity(alpha_source),
              "alpha_customer_elf": identity((work / ("alpha-compiler" + ext)).read_bytes()),
              "alpha_customer_tape": identity(alpha_tape),
              "native_rebuilds": 2, "semantic_controls_each_target": accepted,
              "refusal_controls_each_target": rejected, "native_boundary_controls": boundary_controls,
              "children_maxrss_kib": maxrss_kib()}
    (work / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, sort_keys=True), flush=True)
    print("standalone native compiler and actual compiler customer passed", flush=True)


if __name__ == "__main__":
    main()
