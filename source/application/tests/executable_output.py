"""Exercise native executable publication on a Linux x86-64 host."""

import argparse
import json
import platform
import resource
import shutil
import signal
import stat
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
SAMPLE = ROOT / "samples/programs/arithmetic/led_mixer"
def validate_macos_x86_64_macho(data: bytes) -> None:
    import hashlib
    import struct

    assert len(data) >= 4096, len(data)
    magic, cputype, cpusubtype, filetype, ncmds, sizeofcmds, flags, _res = struct.unpack_from("<8I", data, 0)
    assert magic == 0xFEEDFACF, hex(magic)
    assert cputype == 0x01000007, hex(cputype)
    assert cpusubtype == 3, cpusubtype
    assert filetype == 2, filetype
    assert ncmds == 8 and sizeofcmds == 496, (ncmds, sizeofcmds)

    off = 32
    entry_off = None
    sig_off = None
    sig_size = None
    for _ in range(ncmds):
        cmd, cmdsize = struct.unpack_from("<2I", data, off)
        if cmd == 0x80000028:  # LC_MAIN
            entry_off = struct.unpack_from("<Q", data, off + 8)[0]
        elif cmd == 0x1D:  # LC_CODE_SIGNATURE
            sig_off, sig_size = struct.unpack_from("<2I", data, off + 8)
        off += cmdsize
    assert entry_off == 0x4000, entry_off
    assert sig_off is not None and sig_size is not None and sig_off + sig_size <= len(data), (sig_off, sig_size)

    # _main stub: push rbp; mov rbp, rsp; call rel32; pop rbp; ret
    stub = data[0x4000:0x4010]
    assert stub[:5] == b"\x55\x48\x89\xe5\xe8", stub.hex()
    assert stub[9:11] == b"\x5d\xc3", stub.hex()
    rel32 = struct.unpack_from("<i", stub, 5)[0]
    assert 0x4009 + rel32 >= 0x4010 and 0x4009 + rel32 < sig_off, rel32

    # Darwin BSD syscalls in generated code: write (0x2000004) and exit (0x2000001)
    text_slice = data[0x4010:sig_off]
    assert b"\xb8\x04\x00\x00\x02\x0f\x05" in text_slice, "missing Darwin BSD write syscall 0x2000004"
    assert b"\xb8\x01\x00\x00\x02\x0f\x05" in text_slice, "missing Darwin BSD exit syscall 0x2000001"

    # CS_SuperBlob + CS_CodeDirectory + SHA-256 page digests
    sb_magic, sb_len, sb_count = struct.unpack_from(">3I", data, sig_off)
    assert sb_magic == 0xFADE0CC0 and sb_count >= 1, (hex(sb_magic), sb_count)
    cd_off = sig_off + struct.unpack_from(">I", data, sig_off + 16)[0]
    cd_magic, _cd_len, _cd_ver, _cd_flags, hash_off, ident_off, _n_special, n_code_slots, _code_limit = struct.unpack_from(">9I", data, cd_off)
    assert cd_magic == 0xFADE0C02, hex(cd_magic)
    assert n_code_slots >= 5, n_code_slots
    assert data[cd_off + ident_off : cd_off + ident_off + 9] == b"omega-x64"
    page_shift = data[cd_off + 39]
    assert page_shift == 12, page_shift
    slots_base = cd_off + hash_off
    for page_idx in (0, 4):
        expected = hashlib.sha256(data[page_idx * 4096 : (page_idx + 1) * 4096]).digest()
        recorded = data[slots_base + page_idx * 32 : slots_base + (page_idx + 1) * 32]
        assert expected == recorded, (page_idx, expected.hex(), recorded.hex())


TARGETS = {
    "linux_x86_64": b"\x7fELF",
    "linux_arm64": b"\x7fELF",
    "macos_x86_64": b"\xcf\xfa\xed\xfe",
    "macos_arm64": b"\xcf\xfa\xed\xfe",
    "windows_x86_64": b"MZ",
    "windows_arm64": b"MZ",
}


def mode(path):
    return stat.S_IMODE(path.stat().st_mode)


def check_project(compiler, root, name):
    project = root / name
    shutil.copytree(SAMPLE, project, ignore=shutil.ignore_patterns("build"))
    if name == "stream":
        with (project / "main.omg").open("ab") as source:
            source.write(b"\n" * 245760)

    occupied_sibling = project / ".omega-native-0000000000000000"
    occupied_sibling.write_bytes(b"keep")
    for target, magic in TARGETS.items():
        output = project / target
        report = project / (target + ".json")
        result = subprocess.run(
            [compiler, "build", "--target", target, "--timings", "--report-file",
             report.relative_to(root), "-o", output.relative_to(root), name + "/build.omg"],
            cwd=root, check=True, capture_output=True, timeout=60,
        )
        assert ("mode=" + name).encode() in result.stderr, result.stderr
        assert output.read_bytes().startswith(magic), target
        assert mode(output) == 0o755, (target, name, oct(mode(output)))
        assert json.loads(report.read_bytes())["status"] == "ok"
        assert mode(report) & 0o111 == 0
        assert occupied_sibling.read_bytes() == b"keep"
        if target == "macos_x86_64":
            validate_macos_x86_64_macho(output.read_bytes())
        if target == "linux_x86_64":
            run = subprocess.run([output], cwd=root, capture_output=True, timeout=10)
            assert run.returncode == 70 and run.stdout == b"mix stable: channel clamps, counter rolls\n", run


def check_aggregate_calls(compiler, root):
    project = root / "aggregate-call"
    project.mkdir()
    (project / "build.omg").write_text(
        "use main.omg as app;\n"
        "machine build(builder: @mutable BuildPlan) {\n"
        '    builder.product = BuildProduct::Application { name: "aggregate_call" };\n'
        "    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n"
        "}\n"
    )
    # Test either side of 64 outgoing eightbytes, then a single record over 4 KiB.
    for words in (32, 33, 513):
        source = f"""data Packet [copy] {{ words: [u64; {words}]; }}

machine choose(a: Packet, b: Packet, use_b: bool) -> Packet {{
    transition use_b {{ true -> b, false -> a }}
}}
machine forward(a: Packet, b: Packet, use_b: bool) -> Packet {{ choose(a, b, use_b) }}

machine main() crashes? Trap {{
    mutable left: Packet;
    mutable right: Packet;
    left.words[0] = 11;
    left.words[{words - 1}] = 12;
    right.words[0] = 21;
    right.words[{words - 1}] = 22;
    let first: Packet = forward(left, right, false);
    let second: Packet = forward(left, right, true);
    transition first.words[0] == 11 && first.words[{words - 1}] == 12 && second.words[0] == 21 && second.words[{words - 1}] == 22 {{
        true -> {{}}, _ -> bad()
    }}
}}
machine bad() crashes Trap {{ crash Trap; }}
"""
        (project / "main.omg").write_text(source)
        output = project / f"built-{words}"
        output.mkdir()
        build = subprocess.run(
            [compiler, "build", "--target", "linux_x86_64", "--build-dir", output, "build.omg"],
            cwd=project, stdin=subprocess.DEVNULL, capture_output=True, timeout=180,
        )
        assert build.returncode == 0, (words, build.stderr)
        executable, = [p for p in output.iterdir() if p.is_file() and mode(p) & 0o111]
        subprocess.run([executable], cwd=project, stdin=subprocess.DEVNULL, check=True, timeout=10)


def check_process_arguments_target(compiler, root):
    source = root / "arguments.omg"
    source.write_text(
        "use {omega}/language/core/authority/process_authority.omg as process;\n"
        "use {system}/arguments.omg;\n"
        "use {system}/console.omg;\n"
        "machine main() reaches |process|::ProcessArguments, |process|::StandardOutput {\n"
        "    mutable raw: [u8; 4096];\n"
        "    let len: u64 = |arguments|::CommandLine::read_command_line(@mutable raw);\n"
        "    _ = |console|::Console::write(@raw[0..len]);\n"
        "}\n"
    )
    for target in ("windows_x86_64", "linux_x86_64", "macos_x86_64"):
        output = root / ("arguments-" + target)
        subprocess.run(
            [compiler, "--check", "--target", target, source.name],
            cwd=root, check=True, capture_output=True, timeout=60,
        )
        result = subprocess.run(
            [compiler, "build", "--target", target, "-o", output.name, source.name],
            cwd=root, capture_output=True, timeout=60,
        )
        if target == "windows_x86_64":
            assert result.returncode == 0, result
            image = output.read_bytes()
            assert image.startswith(b"MZ") and b"GetCommandLineA" in image
        else:
            assert result.returncode == 1, (target, result)
            assert not output.exists(), target


def limit_output():
    resource.setrlimit(resource.RLIMIT_FSIZE, (512, 512))
    signal.signal(signal.SIGXFSZ, signal.SIG_IGN)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    compiler = parser.parse_args().compiler.resolve(strict=True)
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        parser.error("the emitted ELF control runs on Linux x86-64")
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        check_aggregate_calls(compiler, root)
        (root / "source").symlink_to(ROOT / "source", target_is_directory=True)
        check_process_arguments_target(compiler, root)
        for name in ("direct", "stream"):
            check_project(compiler, root, name)
        (root / "manifest.txt").write_text("direct/build.omg\nstream/build.omg\n")
        batch = subprocess.run(
            [compiler, "batch-check", "manifest.txt"], cwd=root,
            check=True, capture_output=True, timeout=60,
        )
        assert batch.stdout.splitlines() == [
            b"OK check 0 direct/build.omg", b"OK check 0 stream/build.omg",
        ], batch.stdout
        assert b"batch-check: total=2 ok=2 fail=0" in batch.stderr, batch.stderr
        subprocess.run(
            [compiler, "--emit-psi", "program.psi", "--target", "linux_x86_64", "direct/build.omg"],
            cwd=root, check=True, capture_output=True, timeout=60,
        )
        psi = root / "program.psi"
        assert psi.read_bytes().startswith(b"PSITERM") and mode(psi) & 0o111 == 0
        (root / "mini.omg").write_text("machine main() {}\n")
        line = subprocess.run(
            [compiler], input=b"build mini.omg line.exe\n", cwd=root,
            check=True, capture_output=True, timeout=60,
        )
        assert b"OK build mini.omg" in line.stdout
        assert (root / "line.exe").read_bytes().startswith(b"MZ") and mode(root / "line.exe") == 0o755
        for literal in ("ends-in-backslash" + chr(92), "x:"):
            subprocess.run(
                [compiler, "build", "--target", "linux_x86_64", "-o", literal, "direct/build.omg"],
                cwd=root, check=True, capture_output=True, timeout=60,
            )
            assert mode(root / literal) == 0o755
        occupied = root / "existing-directory"
        occupied.mkdir()
        for name in ("direct", "stream"):
            before = set(root.iterdir())
            refused = subprocess.run(
                [compiler, "build", "--target", "linux_x86_64", "-o", occupied.name, name + "/build.omg"],
                cwd=root, capture_output=True, timeout=60,
            )
            assert refused.returncode == 1 and occupied.is_dir(), refused
            assert set(root.iterdir()) == before
            fresh = root / (name + ".partial")
            existing = root / name / "linux_x86_64"
            expected = existing.read_bytes()
            for out in (fresh, existing):
                before = set(out.parent.iterdir())
                result = subprocess.run(
                    [compiler, "build", "--target", "linux_x86_64", "-o",
                     out.relative_to(root), name + "/build.omg"],
                    cwd=root, capture_output=True, preexec_fn=limit_output, timeout=60,
                )
                assert result.returncode == 1, result
                assert set(out.parent.iterdir()) == before
            assert existing.read_bytes() == expected and mode(existing) == 0o755



if __name__ == "__main__":
    main()
