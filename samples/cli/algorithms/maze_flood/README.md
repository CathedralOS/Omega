# Maze flood

From the repository root, run with a built Omega CLI:

```text
omega run samples/cli/algorithms/maze_flood/main.omg
```

To compare the published native program with the interpreter, run
`mbx xtask sample-gate --filter samples/cli/algorithms/maze_flood` from the repository root.

Press Enter at the closing prompt (EOF also works). Native execution and the
Psi interpreter must both exit **0**. For the comparison, provide finite input
ending at EOF before compilation. The maze's shortest distances are:

```text
 0  1  2  3  4
## ## ## ##  5
10  9  8  7  6
11 ## ## ## ##
12 13 14 15 16
```

The entry context holds only the Console binding. The entry creates a local
`MazeSearch` and passes it explicitly to static machines and states. Cell,
direction, and rendering temporaries are local bindings or state parameters;
each output line and the closing input buffer have their own local storage.

Each displayed row has two trailing spaces, making 16 bytes before LF. The
complete expected stdout, including banner, PASS line and closing prompt, is
235 bytes. The sample gate compares the full stdout fixture and requires empty
stderr for each engine. To check every distance and wall by breadth-first search,
run `python3 samples/cli/algorithms/maze_flood/check_distances.py <captured-stdout>`.

This example composes guarded array reads/writes, loops, integer arithmetic,
and byte rendering. `render_row` returns a Boolean while mutating a borrowed
ASCII-qualified byte owner. It must update the caller's actual line without
changing its live length or losing its ASCII invariant.

On Windows x86-64, pass `--target windows_x86_64` to the sample gate.
The gate accepts package review for measurement.
