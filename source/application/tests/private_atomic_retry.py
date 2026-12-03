"""Check the same private-lock programs with both hosted compilers.

Run through mbx exec with the Rust CLI and Omega-written CLI paths, in that order.
"""
import argparse
import subprocess
import tempfile
from pathlib import Path


FIXTURES = Path(__file__).resolve().parents[3] / "tests/fixtures/synchronization/run"


def check(rust, omega, directory, source, held):
    (directory / "main.omg").write_text(source)
    native = subprocess.run(
        [rust, "--check", "main.omg"], cwd=directory, stdin=subprocess.DEVNULL,
        capture_output=True, text=True, timeout=120,
    )
    if native.returncode != int(held) or (held and "synchronization deadlock" not in native.stderr):
        raise AssertionError(f"Rust CLI exited {native.returncode}\n{native.stdout}{native.stderr}")

    hosted = subprocess.run(
        [omega], cwd=directory, input="check main.omg\n",
        capture_output=True, text=True, timeout=120, check=True,
    )
    lines = hosted.stdout.splitlines()
    if held:
        valid = (
            len(lines) == 1
            and lines[0].startswith("FAIL check main.omg err=234 stage=check ")
            and "synchronization deadlock" in lines[0]
        )
    else:
        valid = lines == ["OK check main.omg"]
    if not valid:
        raise AssertionError(f"Omega-written CLI\n{hosted.stdout}{hosted.stderr}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rust", type=Path)
    parser.add_argument("omega", type=Path)
    args = parser.parse_args()
    rust, omega = args.rust.resolve(strict=True), args.omega.resolve(strict=True)
    ordered = (FIXTURES / "sequential_lock_orders/main.omg").read_text()
    released = (FIXTURES / "private_atomic_lock/main.omg").read_text()
    release = "flag.held.store(0, Publish);"
    assert released.count(release) == 1
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        check(rust, omega, directory, ordered, False)
        check(rust, omega, directory, released, False)
        check(rust, omega, directory, released.replace(release, ""), True)
        for condition, held in (("true", False), ("false", True)):
            conditional_release = f"match {condition} {{ true -> {{ {release} }}, _ -> {{}} }};"
            check(rust, omega, directory, released.replace(release, conditional_release), held)

        # Every forwarding machine returns immediately, but main still has a release to perform.
        callee = "acquire"
        helpers = []
        for depth in range(24):
            name = f"take_{depth}"
            helpers.append(f"machine {name}(flag: @Flag) terminates? {{ {callee}(flag); }}")
            callee = name
        forwarded = released.replace("machine main()", "\n".join([*helpers, "machine main()"]))
        forwarded = forwarded.replace("acquire(@flag);", f"{callee}(@flag);")
        check(rust, omega, directory, forwarded, False)
        check(rust, omega, directory, forwarded.replace(release, ""), True)


if __name__ == "__main__":
    main()
