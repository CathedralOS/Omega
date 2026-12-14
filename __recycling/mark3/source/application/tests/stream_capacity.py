"""Build and run the stock stream writer with exactly 10 MiB of linked code."""

import argparse
import os
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path


SOURCE = Path(__file__).resolve().parents[2]
FIXTURE = Path(__file__).resolve().parent / "fixtures" / "stream_capacity"


def build_project(root, compiler):
    source = root / "source"
    app = source / "application"
    shutil.copytree(FIXTURE, app)
    (app / "cli").mkdir(exist_ok=True)
    for module in ("stream_code.omg", "executable_output.omg"):
        shutil.copyfile(SOURCE / "application" / "cli" / module, app / "cli" / module)
    for packages in ("subsystems", "foundation"):
        shutil.copytree(SOURCE / packages, source / packages, ignore=shutil.ignore_patterns("build"))
    library = SOURCE / "library"
    subprocess.run(
        [compiler, "build", "--offline", "--target", "linux_x86_64", "source/application/build.omg"],
        cwd=root, env=dict(os.environ, OMEGA_LIBRARY_ROOT=str(library)), check=True,
    )
    return app / "build/omega-program"


def expected_image():
    page = bytearray(65536)
    page[0] = 17
    page[-1] = 77
    image = page * 160
    struct.pack_into("<i", image, 0, 16 - 4)
    for pos, target in ((2097152, 10485748), (2162686, 10485748), (10485756, 16)):
        struct.pack_into("<i", image, pos, target - (pos + 4))

    pos = 5242880
    (instruction,) = struct.unpack_from("<I", image, pos)
    branch = (instruction & 0xFC000000) | (((16 - pos) >> 2) & 0x03FFFFFF)
    struct.pack_into("<I", image, pos, branch)

    pos = 7340031
    image[pos] = 0xE8
    struct.pack_into("<i", image, pos + 1, 8200 - (4096 + pos + 5))
    pos = 7340040
    struct.pack_into("<i", image, pos, 20971520 - (4096 + pos + 4))
    return image


def check_large_project(root, selfhost):
    # Each module emits about 325 KiB. The first build fits in the 10 MiB
    # code limit and the second adds one module to the same output path.
    # Zero-argument machines keep the declaration-index parameter table empty.
    project = root / "large"
    project.mkdir()
    (project / "source").symlink_to(SOURCE, target_is_directory=True)
    sample = SOURCE.parent / "samples/programs/arithmetic/led_mixer/build.omg"
    shutil.copyfile(sample, project / "build.omg")
    statements = "".join(f"    value = value ^ {n};\n" for n in range(1, 225))
    for unit in range(33):
        (project / f"unit{unit}.omg").write_text("".join(
            f"public machine value_{unit}_{n}() -> u64 {{\n"
            f"    mutable value: u64 = 7;\n{statements}    value\n}}\n"
            for n in range(128)
        ))

    output = project / "large.elf"
    for units in (32, 33):
        imports = "".join(f"use unit{i}.omg as unit_{i};\n" for i in range(units))
        calls = "".join(f"    _ = |unit_{i}|::value_{i}_0();\n" for i in range(units))
        (project / "main.omg").write_text(
            "use {omega}/language/core/process/process_exit.omg;\n" + imports
            + "machine entry_start() reaches |process_exit|::ProcessExit {\n" + calls
            + "    |process_exit|::ProcessExit::exit_process(23);\n}\n"
        )
        result = subprocess.run(
            [selfhost, "build", "--disable-optimization", "--timings", "--target",
             "linux_x86_64", "-o", output.name, "build.omg"],
            cwd=project, capture_output=True, timeout=120,
        )
        if units == 32:
            assert result.returncode == 0 and b"mode=stream" in result.stderr, result.stderr
            original = output.read_bytes()
            assert 9 * 1024 * 1024 < len(original) <= 10 * 1024 * 1024 + 4096
            assert subprocess.run([output], cwd=project, timeout=30).returncode == 23
        else:
            assert result.returncode == 1 and b"capacity exceeded" in result.stderr, result.stderr
            assert output.read_bytes() == original
        assert not list(project.glob(".omega-native-*"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--selfhost", type=Path, help="also build and launch a generated near-limit project")
    args = parser.parse_args()
    compiler = args.compiler.resolve(strict=True)
    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary)
        driver = build_project(root, compiler)
        output = root / "output"
        output.mkdir()
        subprocess.run([driver], cwd=output, check=True, timeout=60)
        assert {entry.name for entry in output.iterdir()} == {"final.bin"}
        assert (output / "final.bin").read_bytes() == expected_image()
        if args.selfhost:
            selfhost = args.selfhost.resolve(strict=True)
            check_large_project(root, selfhost)


if __name__ == "__main__":
    main()
