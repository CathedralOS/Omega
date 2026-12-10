"""Check Build entry selection through a built Omega CLI."""

import argparse
import shutil
import subprocess
import tempfile
from pathlib import Path


FIXTURES = Path(__file__).resolve().parents[3] / "samples/spec/language/required_output_path"
ENTRY = """use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "example" };
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
}
"""


def check(compiler, directory, diagnostic=None, source="build.omg"):
    result = subprocess.run(
        [compiler, "--check", "--target", "windows_x86_64", source],
        cwd=directory, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120,
    )
    if result.returncode != int(diagnostic is not None) or (diagnostic and diagnostic not in result.stderr):
        raise AssertionError(f"{directory.name}: exit {result.returncode}\n{result.stdout}{result.stderr}")



def check_receiver_owners(compiler, root):
    wrong_owner = "Build entry receiver must name the exact toolchain BuildPlan type"
    local_types = """data BuildPlan<'storage> { product: BuildProduct<'storage>; }
data BuildProduct<'storage> { case Package(name: @'storage [u8]); }
"""
    entry = """machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "example" };
}
"""
    successor = """machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::InterpretedBuild { entry: "next.omg" };
}
"""
    # Keep the later declaration outside the hosted loader's 256 KiB source arena.
    next_batch = "\n" + " " * 300_000 + "\n"
    for name, files, expected in (
        ("product_declares_plan", {
            "build.omg": ENTRY,
            "main.omg": "data BuildPlan { marker: u64; }\nmachine main() { let plan: BuildPlan = BuildPlan { marker: 7 }; }",
        }, None),
        ("borrow_alias", {
            "build.omg": "use types.omg as types;\ndata Receiver = @mutable |types|::Plan;\n"
                         + entry.replace("plan: @mutable BuildPlan", "plan: Receiver"),
            "types.omg": "public data Plan = BuildPlan;",
        }, None),
        ("qualified_alias_same_leaf", {
            "build.omg": "use types.omg as types;\ndata Other { marker: u64; }\n"
                         + entry.replace("@mutable BuildPlan", "@mutable |types|::Other"),
            "types.omg": "public data Other = BuildPlan;",
        }, None),
        ("nested_field_plan", {
            "build.omg": "data Item { plan: data BuildPlan { marker: u64; }; }\n" + entry,
        }, None),
        ("authored_plan", {"build.omg": local_types + entry}, wrong_owner),
        ("different_record", {
            "build.omg": "data LocalPlan<'storage> { product: BuildProduct<'storage>; }\n"
                         + entry.replace("@mutable BuildPlan", "@mutable LocalPlan"),
        }, wrong_owner),
        ("successor_different_record", {
            "build.omg": successor,
            "next.omg": "data LocalPlan<'storage> { product: BuildProduct<'storage>; }\n"
                        + entry.replace("@mutable BuildPlan", "@mutable LocalPlan"),
        }, wrong_owner),
        ("later_authored_plan", {"build.omg": entry + next_batch + local_types}, wrong_owner),
        ("successor_authored_plan", {"build.omg": successor, "next.omg": local_types + entry}, wrong_owner),
    ):
        case = root / name
        case.mkdir()
        for path, text in files.items():
            (case / path).write_text(text, encoding="utf-8")
        check(compiler, case, expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--receiver-only", action="store_true", help="check the selected Build receiver only")
    args = parser.parse_args()
    compiler = args.compiler.resolve(strict=True)
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        check_receiver_owners(compiler, root)
        if args.receiver_only:
            return
        for name, build, diagnostic in (
            ("valid", ENTRY + "machine helper() { machine build(x: u8) {} }\n", None),
            ("ambiguous", ENTRY + "machine build(other: @mutable BuildPlan) {}\n", "multiple free build machines"),
            ("long_valid", ENTRY.replace("\n}\n", "\n" + " " * 9000 + "}\n"), None),
            ("long_ambiguous", ENTRY + " " * 9000 + "machine build(other: @mutable BuildPlan) {}\n", "multiple free build machines"),
            ("extra_parameter", ENTRY.replace("plan: @mutable BuildPlan", "plan: @mutable BuildPlan, other: u8"), "one original BuildPlan parameter"),
            ("default", "machine main() {}\n", None),
        ):
            directory = root / name
            directory.mkdir()
            (directory / "build.omg").write_text(build)
            (directory / "main.omg").write_text("machine main() {}\n")
            check(compiler, directory, diagnostic)

        # Keep the command's working directory fixed so the path itself is one OS argument.
        for name, diagnostic in (("valid", None), ("ambiguous", "multiple free build machines")):
            spaced = root / f"{name} with spaces"
            shutil.copytree(root / name, spaced)
            check(compiler, root, diagnostic, str(Path(name) / "build.omg"))
            check(compiler, root, diagnostic, str(Path(spaced.name) / "build.omg"))

        named = root / "named"
        named.mkdir()
        (named / "main.omg").write_text("machine main() {}\n")
        (named / "build.omg").write_text("machine build(left: u8, right: u8) {}\n")
        selected = named / "release.omg"
        selected.write_text(ENTRY)
        check(compiler, root, source="named/release.omg")
        selected.write_text("machine main() { machine build(ignored: u8) {} }\n")
        check(compiler, named, source=selected.name)
        selected.write_text("machine main() {}\nmachine build(left: u8, right: u8) {}\n")
        check(compiler, named, "one original BuildPlan parameter", selected.name)
        # The two free declarations fall in different source windows.
        selected.write_text(ENTRY + " " * 240000 + "machine build(other: @mutable BuildPlan) {}\n")
        check(compiler, named, "multiple free build machines", selected.name)
        selected.write_text(" " * 240000 + "machine main() {}\n")
        check(compiler, named, source=selected.name)

        # The apparent Build begins in a line comment opened in the previous window.
        selected.write_text("//" + " " * 240000 + "machine build(left: u8, right: u8) {}\nmachine main() {}\n")
        check(compiler, named, source=selected.name)

        # Only the explicitly selected Build can supply the meter package.
        meter = named / "meter"
        meter.mkdir()
        (meter / "build.omg").write_text(
            'machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "meter" }; }\n'
        )
        (meter / "reading.omg").write_text("public machine reading() -> u8 { 7 }\n")
        selected.write_text("use {meter}/reading.omg as meter;\nmachine main() { let value: u8 = |meter|::reading(); }\n")
        (named / "build.omg").write_text(
            "use {omega}/build/dependency.omg;\n" + ENTRY.replace("main.omg", "release.omg").replace(
                "    Build::bind", '    _ = Build::dependency(plan, |dependency|::from_source(Source::Path { location: "meter" }));\n    Build::bind'
            )
        )
        check(compiler, named, "unresolved package dependency", selected.name)
        check(compiler, named)

        successor = root / "successor"
        successor.mkdir()
        (successor / "build.omg").write_text(
            'machine build(plan: @mutable BuildPlan) {\n'
            '    plan.product = BuildProduct::InterpretedBuild { entry: "next.omg" };\n}\n'
        )
        (successor / "next.omg").write_text("machine main() {}\n")
        check(compiler, successor, "declares no free build machine")

        required_output = root / "required_output"
        shutil.copytree(FIXTURES / "local", required_output, ignore=shutil.ignore_patterns("build"))
        check(compiler, required_output)
        (required_output / "build.omg").rename(required_output / "publish.omg")
        check(compiler, required_output, source="publish.omg")

        # Per-target Build::bind positive + negative twin for macos_x86_64
        mac_bind = root / "mac_bind"
        mac_bind.mkdir()
        (mac_bind / "main.omg").write_text(
            "machine mac_main() -> u8 { 77 }\nmachine win_main() -> u8 { 33 }\n",
            encoding="utf-8",
        )
        (mac_bind / "build.omg").write_text(
            'use main.omg as app;\n'
            'machine build(plan: @mutable BuildPlan) {\n'
            '    plan.product = BuildProduct::Application { name: "mac_bind" };\n'
            '    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::mac_main);\n'
            '    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::win_main);\n'
            '}\n',
            encoding="utf-8",
        )
        mac_out = mac_bind / "mac_out"
        res_pos = subprocess.run(
            [compiler, "build", "--target", "macos_x86_64", "-o", str(mac_out), "build.omg"],
            cwd=mac_bind, capture_output=True, text=True, timeout=60,
        )
        assert res_pos.returncode == 0, res_pos.stderr
        raw_mac = mac_out.read_bytes()
        import struct as _struct
        assert _struct.unpack_from("<2I", raw_mac, 0) == (0xFEEDFACF, 0x01000007), raw_mac[:16].hex()

        # Negative twin: only windows_x86_64 bound -> --target macos_x86_64 must fail closed
        (mac_bind / "build.omg").write_text(
            'use main.omg as app;\n'
            'machine build(plan: @mutable BuildPlan) {\n'
            '    plan.product = BuildProduct::Application { name: "mac_bind" };\n'
            '    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::win_main);\n'
            '}\n',
            encoding="utf-8",
        )
        mac_neg_out = mac_bind / "mac_neg_out"
        res_neg = subprocess.run(
            [compiler, "build", "--target", "macos_x86_64", "-o", str(mac_neg_out), "build.omg"],
            cwd=mac_bind, capture_output=True, text=True, timeout=60,
        )
        assert res_neg.returncode != 0, "unbound macos_x86_64 target unexpectedly succeeded"
        assert not mac_neg_out.exists(), "failed build wrote output executable"


if __name__ == "__main__":
    main()
