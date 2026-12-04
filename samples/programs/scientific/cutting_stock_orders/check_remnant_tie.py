"""Check the frozen remnant_required transcript by enumerating labeled cuts."""

from itertools import product
from pathlib import Path


def main():
    data = Path(__file__).resolve().parent / "data"
    fresh, remnant, kerf, *orders = map(
        int, (data / "remnant_required.stdin").read_bytes().split()
    )
    capacities = (fresh, fresh, remnant)
    candidates = []
    examined = 0
    for assignment in product(range(4), repeat=len(orders)):
        examined += 1
        stocks = []
        for stock, capacity in enumerate(capacities):
            cuts = [length for length, label in zip(orders, assignment) if label == stock]
            count = len(cuts)
            useful = sum(cuts)
            loss = kerf * count
            left = capacity - useful - loss if count else 0
            stocks.append((stock, capacity, count, useful, loss, left))
        if any(row[5] < 0 for row in stocks):
            continue
        opened = [row for row in stocks if row[2]]
        score = (
            sum(row[2] for row in opened),
            sum(row[3] for row in opened),
            -sum(row[0] < 2 for row in opened),
            -sum(row[1] for row in opened),
        )
        code = sum(label * 4**index for index, label in enumerate(assignment))
        candidates.append((score, code, assignment, stocks))

    best = max(candidate[0] for candidate in candidates)
    winners = [candidate for candidate in candidates if candidate[0] == best]
    _, code, assignment, stocks = min(winners, key=lambda candidate: candidate[1])
    count, useful, neg_fresh, neg_material = best
    material = -neg_material
    loss = sum(row[4] for row in stocks)
    reuse = sum(row[5] for row in stocks if row[5] >= 5)
    scrap = sum(row[5] for row in stocks if row[5] < 5)
    assert examined == 256 and len(winners) > 1 and 2 in assignment
    assert material == useful + loss + reuse + scrap
    rows = [("summary", (count, useful, -neg_fresh, material, len(winners), code))]
    rows.extend(("order", row) for row in zip(range(len(orders)), orders, assignment))
    rows.extend(("stock", row) for row in stocks)
    rows.append(("certificate", (material, useful, loss, reuse, scrap)))
    transcript = "".join(
        name + " " + "".join(f"{value:04d} " for value in fields) + "\n"
        for name, fields in rows
    ).encode("ascii")
    assert transcript == (data / "remnant_required.stdout").read_bytes()
    print(f"{examined} assignments, {len(winners)} optimal codes: "
          + ", ".join(str(candidate[1]) for candidate in sorted(winners)))


if __name__ == "__main__":
    main()
