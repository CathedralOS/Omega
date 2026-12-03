"""Check two_point and empty captures. Each directory holds NAME.{stdout,stderr,exit}."""

import argparse
from decimal import Decimal, localcontext
import json
from pathlib import Path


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


def check_capture(directory, case, expected):
    def read(ext):
        return (directory / f"{case}.{ext}").read_bytes()

    stdout = read("stdout")
    require(read("stderr") == b"", f"{directory}/{case}: expected empty stderr")
    require(int(read("exit")) == (64 if case == "empty" else 0), f"{directory}/{case}: exit")
    if case == "empty":
        require(stdout == b"error invalid input\n", f"{directory}/{case}: invalid-input text")
        return stdout
    lines = stdout.decode("ascii").splitlines()
    require(len(lines) == 1 + 2*len(expected)
            and lines[0] == "status ordinary-kriging; decimal scientific tokens", "unexpected rows")
    for index, reference in enumerate(expected):
        query = lines[1 + 2*index].split()
        weights = lines[2 + 2*index].split()
        require(len(query) == 5 and query[0] == "query" and len(weights) == 3
                and weights[0] == "weights", f"malformed query {index}")
        prediction, variance, residual, bias = map(Decimal, query[1:])
        w1, w2 = map(Decimal, weights[1:])
        for actual, wanted in zip((prediction, variance, w1, w2), reference):
            close(actual, wanted)
        for value in (residual, bias, abs(w1 + w2 - 1)):
            require(value.is_finite() and 0 <= value <= Decimal("1e-9"), f"residual {value}")
    return stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path)
    parser.add_argument("psi", type=Path)
    args = parser.parse_args()
    expected = list(predictions())
    frozen = json.loads((SAMPLE / "validation/frozen.json").read_text())
    rows = frozen["cases"]["two_point"]["expected"]["queries"]
    for reference, row in zip(expected, rows, strict=True):
        for observed, number in zip(reference, [row["prediction"], row["variance"], *row["weights"]], strict=True):
            close(observed, Decimal(number))
    for case in ("two_point", "empty"):
        native = check_capture(args.native, case, expected)
        psi = check_capture(args.psi, case, expected)
        require(native == psi, f"{case}: native and Psi stdout differ")


if __name__ == "__main__":
    with localcontext() as context:
        context.prec = 80
        main()
