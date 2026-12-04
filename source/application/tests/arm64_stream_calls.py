"""Verify both Linux ARM64 stream call relocations against the authored callee literals."""

import argparse
import struct
import subprocess
import tempfile
from pathlib import Path


def arm64_calls(image):
    # Follow the ELF entry's BL to the main machine, then follow its calls to
    # the two leaf machines. Each returns one MOVZ-immediate literal.
    def word(at):
        return struct.unpack_from("<I", image, at)[0]

    def destination(at):
        instruction = word(at)
        assert instruction >> 26 == 0b100101
        immediate = instruction & ((1 << 26) - 1)
        if immediate & (1 << 25):
            immediate -= 1 << 26
        return at + 4 * immediate

    entry, headers = struct.unpack_from("<QQ", image, 24)
    segment_offset, segment_address = struct.unpack_from("<QQ", image, headers + 8)
    main = destination(segment_offset + entry - segment_address)
    literals = []
    for at in range(main, len(image), 4):
        if word(at) >> 26 == 0b100101:
            first = word(destination(at))
            assert first & 0xFF800000 == 0xD2800000
            literals.append((first >> 5) & 0xFFFF)
        if word(at) == 0xD65F03C0:
            break
    return literals


def check_arm64_calls(root, selfhost):
    project = root / "arm"
    project.mkdir()
    (project / "build.omg").write_text(
        'use main.omg as app;\nmachine build(b: @mutable BuildPlan) {\n'
        '    b.product = BuildProduct::Application { name: "calls" };\n'
        '    Build::bind(b, linux_arm64::ProgramEntry, |app|::entry_start);\n}\n'
    )
    (project / "prior.omg").write_text(
        "public machine prior_a() -> u32 { 79 }\npublic machine prior_b() -> u32 { 97 }\n"
    )
    (project / "callee.omg").write_text(
        "public machine first() -> u32 { 17 }\npublic machine second() -> u32 { 37 }\n"
    )
    main = (
        "use prior.omg as other;\nuse callee.omg as call;\n"
        "machine entry_start() { _ = |other|::prior_b(); _ = |call|::second(); }\n"
    )
    for name, padding in (("direct", 0), ("stream", 245760)):
        (project / "main.omg").write_text(main + "\n" * padding)
        result = subprocess.run(
            [selfhost, "build", "--disable-optimization", "--timings", "--target", "linux_arm64",
             "-o", name, "build.omg"], cwd=project, capture_output=True, check=True, timeout=60,
        )
        assert ("mode=" + name).encode() in result.stderr
        assert arm64_calls((project / name).read_bytes()) == [97, 37], name


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path, help="Omega-written compiler executable")
    compiler = parser.parse_args().compiler.resolve(strict=True)
    with tempfile.TemporaryDirectory() as temp:
        check_arm64_calls(Path(temp), compiler)


if __name__ == "__main__":
    main()
