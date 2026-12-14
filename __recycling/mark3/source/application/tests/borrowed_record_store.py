"""Exercise whole-record stores through borrows in the Omega-written Psi runner."""
import argparse
import shutil
import subprocess
import tempfile
from pathlib import Path


FIXTURES = Path(__file__).resolve().parents[3] / "tests/fixtures/ownership/run"


def check(omega, project, expected):
    artifact = project / "program.psi"
    target = ["--target", "linux_x86_64"]
    subprocess.run([omega, "build", *target, "--emit-psi", artifact, "build.omg"],
                   cwd=project, check=True)
    for source in ("build.omg", artifact.name):
        output = project / source.replace(".", "-")
        output.mkdir()
        result = subprocess.run([omega, "run", *target, "--outputs", output, source], cwd=project)
        rows = (output / "termination.tsv").read_text().splitlines()
        if rows != ["case\tstatus\thost_err", f"0\t{expected}\t0"] or result.returncode != int(expected == "fault"):
            raise AssertionError(f"{project.name}/{source} returned {result.returncode} with {rows}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("omega", type=Path)
    omega = parser.parse_args().omega.resolve(strict=True)
    with tempfile.TemporaryDirectory() as scratch:
        for name in ("borrowed_root_replacement", "borrowed_projected_replacement"):
            check(omega, shutil.copytree(FIXTURES / name, Path(scratch) / name), "ok")
        wrong = shutil.copytree(FIXTURES / "borrowed_projected_replacement", Path(scratch) / "wrong_neighbor")
        main_source = wrong / "main.omg"
        text = main_source.read_text()
        assert text.count("box.after == 13") == 1
        main_source.write_text(text.replace("box.after == 13", "box.after == 0"))
        check(omega, wrong, "fault")


if __name__ == "__main__":
    main()
