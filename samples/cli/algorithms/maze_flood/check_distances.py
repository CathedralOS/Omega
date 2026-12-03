"""Check a captured maze transcript against a four-neighbor breadth-first search."""

import argparse
from collections import deque
from pathlib import Path

# The five rows of search.walls in main.omg. A dot is an open cell.
MAZE = (".....", "####.", ".....", ".####", ".....")


def check_distances(transcript):
    lines = transcript.split(b"\n")
    if len(transcript) != 235 or not transcript.isascii() or len(lines) != 9 or lines[-1]:
        raise ValueError("expected eight LF-terminated ASCII lines totaling 235 bytes")

    distances = {(0, 0): 0}
    queue = deque(distances)
    while queue:
        row, col = queue.popleft()
        for dr, dc in ((0, 1), (0, -1), (1, 0), (-1, 0)):
            r, c = row + dr, col + dc
            if 0 <= r < 5 and 0 <= c < 5 and MAZE[r][c] == "." and (r, c) not in distances:
                distances[r, c] = distances[row, col] + 1
                queue.append((r, c))

    for r, terrain in enumerate(MAZE):
        line = lines[r + 1]
        if len(line) != 16 or line[2:15:3] != b" " * 5 or line[-1:] != b" ":
            raise ValueError(f"row {r} has invalid width or spacing")
        for c, cell in enumerate(terrain):
            expected = b"##" if cell == "#" else f"{distances[r, c]:2d}".encode("ascii")
            actual = line[3 * c : 3 * c + 2]
            if actual != expected:
                raise ValueError(f"cell ({r}, {c}): expected {expected!r}, got {actual!r}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stdout", type=Path)
    args = parser.parse_args()
    try:
        check_distances(args.stdout.read_bytes())
    except ValueError as error:
        parser.exit(1, f"{error}\n")
