# Maze flood

From the repository root, run with a built Omega CLI:

```text
omega run samples/cli/algorithms/maze_flood/build.omg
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
feed the captured stdout to the Omega checker from the repository root. It exits
0 on success and reports malformed transcripts on stderr with exit 1.

On a fresh checkout, run `omega packages update --project tests/support/maze_distances`
to review the checker's bundled system dependency. If a review is pending,
record your decisions in the indicated review file and run
`omega packages update --resume --project tests/support/maze_distances`. Run the checker with the transcript on stdin.

```sh
omega run tests/support/maze_distances/build.omg < captured-stdout.txt
```

This example composes guarded array reads/writes, loops, integer arithmetic,
and byte rendering. `render_row` returns a Boolean while mutating a borrowed
ASCII-qualified byte owner. It must update the caller's actual line without
changing its live length or losing its ASCII invariant.

On Windows x86-64, pass `--target windows_x86_64` to the sample gate.
The gate accepts package review for measurement.
