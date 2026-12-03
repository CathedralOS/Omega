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


def run_single_worker(rust, omega, directory):
    interpreted = subprocess.run(
        [rust, "run", "main.omg"], cwd=directory, stdin=subprocess.DEVNULL,
        capture_output=True, text=True, timeout=120, check=True,
    )
    if "Psi exit 0" not in (interpreted.stdout + interpreted.stderr).splitlines():
        raise AssertionError(f"Rust CLI run\n{interpreted.stdout}{interpreted.stderr}")
    hosted = subprocess.run(
        [omega], cwd=directory, input="run main.omg\n",
        capture_output=True, text=True, timeout=120, check=True,
    )
    if hosted.stdout.splitlines() != ["OK run main.omg exit=0"]:
        raise AssertionError(f"Omega-written CLI run\n{hosted.stdout}{hosted.stderr}")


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
        run_single_worker(rust, omega, directory)
        check(rust, omega, directory, released, False)
        check(rust, omega, directory, released.replace(release, ""), True)
        # The same private cell remains usable after each borrow ends.
        one_cycle = f"acquire(@flag);\n    {release}"
        assert released.count(one_cycle) == 1
        repeated = released.replace(one_cycle, "\n    ".join([one_cycle] * 32))
        check(rust, omega, directory, repeated, False)
        run_single_worker(rust, omega, directory)
        last_release = repeated.rindex(release)
        still_held = repeated[:last_release] + repeated[last_release + len(release):]
        check(rust, omega, directory, still_held, True)

        # Completed borrows must leave room to check the next acquisition.
        helper = "machine observe(flag: @Flag) {}"
        wide = released.replace("machine main()", f"{helper}\n\nmachine main()")
        wide = wide.replace("    acquire(@flag);", "    observe(@flag);\n" * 260 + "    acquire(@flag);", 1)
        check(rust, omega, directory, wide, False)
        check(rust, omega, directory, wide.replace(release, ""), True)

        for condition, held in (("true", False), ("false", True)):
            conditional_release = f"match {condition} {{ true -> {{ {release} }}, _ -> {{}} }};"
            check(rust, omega, directory, released.replace(release, conditional_release), held)

        # A suspended helper must still execute its release after its child returns.
        helpers = ["machine observe(flag: @Flag) {}"]
        callee = "acquire"
        for depth in range(11):
            name = f"take_{depth}"
            helpers.append(f"machine {name}(flag: @Flag) terminates? {{ {callee}(flag); observe(flag); }}")
            callee = name
        wrapped = released.replace("machine main()", "\n".join([*helpers, "machine main()"]))
        wrapped = wrapped.replace("acquire(@flag);", f"{callee}(@flag);")
        check(rust, omega, directory, wrapped, False)
        run_single_worker(rust, omega, directory)
        check(rust, omega, directory, wrapped.replace(release, ""), True)

        resumed_release = wrapped.replace(release, "").replace("take_4(flag); observe(flag);", f"take_4(flag); {release}")
        check(rust, omega, directory, resumed_release, False)
        run_single_worker(rust, omega, directory)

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
