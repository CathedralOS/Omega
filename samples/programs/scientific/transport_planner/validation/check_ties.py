"""Check the authored ties report by enumerating all row-conserving tables."""

from itertools import product
from pathlib import Path


def row_allocations(total):
    return [row for row in product(range(total + 1), repeat=3) if sum(row) == total]


def main():
    data = Path(__file__).resolve().parents[1] / "data"
    values = list(map(int, (data / "ties.txt").read_text().split()))
    supplies, demands, costs = values[:3], values[3:6], values[6:]
    feasible = []
    for rows in product(*(row_allocations(total) for total in supplies)):
        if list(map(sum, zip(*rows))) == demands:
            cells = [cell for row in rows for cell in row]
            cost = sum(x * y for x, y in zip(cells, costs, strict=True))
            feasible.append((cost, rows))

    minimum, selected = min(feasible)
    ties = sum(cost == minimum for cost, _ in feasible)
    if ties < 2:
        raise ValueError("fixture must exercise tie selection")
    lines = ["OPTIMAL: shipments", *(" ".join(map(str, row)) for row in selected),
             f"total_cost {minimum:+05d}"]
    report = ("\n".join(lines) + "\n").encode("ascii")
    if report != (data / "ties.expected.txt").read_bytes():
        raise ValueError("authored report differs from enumerated optimum")
    print(f"{len(feasible)} feasible tables, {ties} optimal, selected {selected}")


if __name__ == "__main__":
    main()
