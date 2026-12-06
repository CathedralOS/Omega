"""Check that each file keeps its own import bindings after a source-window refill."""

import argparse
import subprocess
from pathlib import Path

from byte_observation import run_native, run_psi, scratch_dir, write_build
from spec_parity import detect_host_target


def check_imports(compiler):
    canonical = "{omega}/language/core/byte_observation/byte_observation.omg"
    with scratch_dir() as tmp:
        root = Path(tmp)
        (root / "shadow.omg").write_text(
            "public machine valid_utf8(text: @[u8]) -> bool { false }\n"
        )
        (root / "local.omg").write_text(
            "use shadow.omg as bytes;\n"
            "public machine accepts(text: @[u8]) -> bool { |bytes|::valid_utf8(text) }\n"
        )
        imports = f"""use {canonical} as bytes;
use {canonical};
use local.omg;
"""
        body = """machine main() crashes? Trap {
    let text: [u8; 1] = [65];
    let input: @[u8] = @text[..];
    transition |bytes|::valid_utf8(input) && |byte_observation|::ascii_only(input) && !|local|::accepts(input) {
        true -> done(),
        _ -> wrong_import()
    }
    machine done() {}
    machine wrong_import() crashes Trap { crash Trap; }
}
"""
        (root / "main.omg").write_text(imports + body)
        write_build(root, "linux_x86_64")
        run_psi(compiler, root, "build.omg")
        # The project's 224 KiB source window cannot retain the imports when
        # reading main. A second use of the same alias in local.omg must stay local.
        previous = imports + "\n" * 245760
        (root / "main.omg").write_text(previous + body)
        native_target = detect_host_target()
        write_build(root, native_target)
        run_native(compiler, root, native_target)

        (root / "main.omg").write_text(previous + "use shadow.omg as bytes;\n" + body)
        rejected = subprocess.run(
            [compiler, "--check", "--target", native_target, "build.omg"],
            cwd=root, text=True, capture_output=True, timeout=120,
        )
        message = rejected.stdout + rejected.stderr
        if rejected.returncode == 0 or "duplicate file import alias" not in message:
            raise AssertionError(f"{compiler}: expected the duplicate-alias diagnostic\n{message}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compilers", nargs="+", type=Path)
    for path in parser.parse_args().compilers:
        check_imports(path.resolve(strict=True))
