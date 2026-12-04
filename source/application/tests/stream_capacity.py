"""Build and run the stock stream writer with exactly 10 MiB of linked code."""

import argparse
import os
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path


SOURCE = Path(__file__).resolve().parents[2]
FIXTURE = Path(__file__).with_name("stream_capacity")


def build_project(root, compiler):
    source = root / "source"
    app = source / "application"
    shutil.copytree(FIXTURE, app)
    for module in ("stream_code.omg", "executable_output.omg"):
        shutil.copyfile(SOURCE / "application" / module, app / module)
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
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


if __name__ == "__main__":
    main()
