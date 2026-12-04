"""Run the native kriging image and compare with omega run --input/--outputs captures."""

import argparse
import csv
from decimal import Decimal, localcontext
import json
from pathlib import Path
import subprocess


SAMPLE = Path(__file__).resolve().parents[1]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def predictions():
    """Eliminate the multiplier by subtracting the two ordinary-kriging rows."""
    tokens = iter(map(Decimal, (SAMPLE / "data/two_point.stdin").read_text().split()))
    count, queries, variance, scale, noise = (next(tokens) for _ in range(5))
    require(count == 2, "two_point needs two observations")
    x1, y1, z1, x2, y2, z2 = (next(tokens) for _ in range(6))

    def covariance(dx, dy):
        return variance * (-(dx * dx + dy * dy).sqrt() / scale).exp()

    diagonal = variance + noise
    between = covariance(x1 - x2, y1 - y2)
    for _ in range(int(queries)):
        x, y = next(tokens), next(tokens)
        c1, c2 = covariance(x - x1, y - y1), covariance(x - x2, y - y2)
        w1 = (1 + (c1 - c2) / (diagonal - between)) / 2
        w2 = 1 - w1
        # Expand the mean-square error of the weighted observations at the query.
        mse = variance + diagonal * (w1*w1 + w2*w2) + 2*between*w1*w2 - 2*(w1*c1 + w2*c2)
        yield w1*z1 + w2*z2, mse, w1, w2
    require(next(tokens, None) is None, "unexpected trailing fixture input")


def close(actual, expected):
    require(actual.is_finite() and abs(actual - expected) <= Decimal("1e-7"),
            f"expected {expected}, observed {actual}")


def check_stdout(case, stdout, expected, checker):
    wanted_exit = 64 if case == "empty" else 0
    verified = subprocess.run([checker], input=stdout, capture_output=True, timeout=30)
    require(verified.returncode == wanted_exit and not verified.stderr,
            f"{case}: capture verifier exited {verified.returncode}: {verified.stderr!r}")
    if case == "empty":
        require(not verified.stdout, "unexpected numeric output for invalid input")
        return

    # The filter preserves each original decimal token for the 80-digit oracle.
    rows = verified.stdout.splitlines()
    require(len(rows) == len(expected), f"expected {len(expected)} queries, observed {len(rows)}")
    for row, reference in zip(rows, expected):
        prediction, variance, w1, w2 = map(Decimal, row.decode("ascii").split())
        for actual, wanted in zip((prediction, variance, w1, w2), reference):
            close(actual, wanted)
        require(abs(w1 + w2 - 1) <= Decimal("1e-9"), f"weight sum {w1 + w2}")


def checked_predictions():
    expected = list(predictions())
    frozen = json.loads((SAMPLE / "validation/frozen.json").read_text())
    rows = frozen["cases"]["two_point"]["expected"]["queries"]
    for reference, row in zip(expected, rows, strict=True):
        for observed, number in zip(reference, [row["prediction"], row["variance"], *row["weights"]], strict=True):
            close(observed, Decimal(number))
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-oracle", action="store_true", help="compare analytic and frozen predictions only")
    parser.add_argument("--checker", type=Path, help="published Omega capture verifier executable")
    parser.add_argument("native", type=Path, nargs="?", help="published native executable")
    parser.add_argument("psi", type=Path, nargs="?", help="Psi batch output directory")
    args = parser.parse_args()
    if args.check_oracle:
        if args.native or args.psi or args.checker:
            parser.error("--check-oracle accepts no executable or capture directory")
        for index, (prediction, variance, w1, w2) in enumerate(checked_predictions(), 1):
            print(f"query {index}: prediction={prediction:.15g} variance={variance:.15g} weights={w1:.15g},{w2:.15g}")
        return
    if not args.native or not args.psi:
        parser.error("provide the native executable and Psi batch output directory")
    checker = args.checker
    if checker is None:
        checker = SAMPLE.parents[3] / "tests/support/kriging_two_point/build/omega-program"
        if not checker.is_file():
            checker = checker.with_suffix(".exe")
    if not checker.is_file():
        parser.error("build tests/support/kriging_two_point/build.omg or pass --checker <executable>")
    checker = checker.resolve()
    expected = checked_predictions()
    with (args.psi / "results.tsv").open(newline="") as results:
        cases = sorted(csv.DictReader(results, delimiter="\t"), key=lambda row: row["case"])
    require([row["case"] for row in cases] == ["empty", "two_point"], "expected two Psi cases")
    for row in cases:
        case = row["case"]
        require(row["termination"] == "exit", f"{case}: Psi termination {row['termination']}")
        psi = (args.psi / f"{case}.stdout").read_bytes()
        native = subprocess.run([args.native.resolve()], input=(SAMPLE / f"data/{case}.stdin").read_bytes(),
                                capture_output=True, timeout=30)
        psi_stderr = (args.psi / f"{case}.stderr").read_bytes()
        for engine, status, stderr in (("native", native.returncode, native.stderr),
                                       ("Psi", int(row["detail"]), psi_stderr)):
            require(status == (64 if case == "empty" else 0), f"{case}: {engine} exit {status}")
            require(not stderr, f"{case}: {engine} stderr {stderr!r}")
        require(native.stdout == psi, f"{case}: native and Psi stdout differ")
        check_stdout(case, psi, expected, checker)


if __name__ == "__main__":
    with localcontext() as context:
        context.prec = 80
        main()
