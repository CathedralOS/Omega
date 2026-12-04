# Bounded resource scheduler (IND02)

See [scientific validation](../README.md) for the current status of this sample’s Rust execution driver.

This complete console application computes an optimal nonpreemptive schedule
for up to four tasks, two renewable resources and finish-to-start precedence.
It owns its model, parser, search, verifier and rendering. Its only product
dependency is the existing standard console provider; no active worker or
in-progress numerics library is needed.

Send one ASCII line on stdin:

```text
count capacity_A capacity_B duration_0 demand_0A demand_0B predecessors_0 ...
4 3 2 2 1 0 0 3 2 1 1 2 1 1 1 1 1 1 6
```

The first three fields are the task count (0–4) and capacities (0–4). Each
zero-based task contributes four fields: duration (1–5), demand on each
resource (0–4), and a predecessor mask. Bit `j` means task `j` must finish
before this task starts. Masks cannot name the task itself or an absent task.
Numbers are unsigned ASCII decimal, at most 99, separated by space, tab, CR or
LF. EOF may end a nonempty line. A full 256-byte buffer without LF is rejected;
only the first line is a request. Missing, extra, negative and malformed fields
are rejected. Zero tasks, including zero capacities, are valid.

The result lists starts and ends in task-ID order, then makespan:

```text
TASK 00 START 00 END 02
TASK 01 START 02 END 05
TASK 02 START 02 END 04
TASK 03 START 05 END 06
MAKESPAN 06
```

Intervals are half-open `[start,end)`. All results are integers: tolerance is
exactly zero. Equal optima choose the lexicographically smallest start vector
in task-ID order. Success exits 0; malformed/out-of-domain input prints
`INVALID` and exits 2; a cycle or resource demand exceeding its capacity prints
`IMPOSSIBLE` and exits 3. A failed internal invariant prints
`INVARIANT_FAILURE` and exits 4. There is no interactive closing pause.

`domain/solver.omg` enumerates 256 radix-four priority words, discarding repeated
IDs, nonexistent IDs and precedence-incompatible orders. For each legal order
it inserts each task at its earliest capacity-feasible time, checking every
occupied tick on both resources. Serial schedule generation spans the active
schedules. For a regular makespan objective an optimum can be made active by
left-shifting tasks; the lexicographically first optimum must also be active.
Thus this bounded search contains both the optimal makespan and its chosen tie.
The sum of durations is at most 20, and every feasible acyclic instance admits
a serial schedule within that horizon. `domain/verify.omg` separately recomputes
every duration, precedence inequality, per-tick capacity and maximum end before
any output is emitted. Wrapping integer carriers are private implementation
storage; admitted bounds exclude overflow in this algorithm.

Existing samples were compared before authoring: `simulation/alarm_scheduler`
is a scripted alarm-state dispatcher; `systems/task_runner` accumulates a score
through scripted task variants; `algorithms/maze_flood` computes BFS distances;
`algorithms/bubble_sort` sorts a fixed array. None has resource-capacity placement,
precedence-constrained optimal search or independent optimum verification.

To run the diamond request on Linux x86-64, use the package Build from the repository root.

```sh
sample=samples/programs/scientific/resource_scheduler
out=$(mktemp -d)
omega --target linux_x86_64 --build-dir "$out/native" "$sample/build.omg"
"$out/native/omega-program" < "$sample/input.txt" > "$out/diamond.native"
omega run --target linux_x86_64 --input "$sample/data/diamond.input" --outputs "$out/psi" "$sample/build.omg"
cmp "$sample/expected_stdout.txt" "$out/diamond.native"
cmp "$out/diamond.native" "$out/psi/diamond.stdout"
cat "$out/psi/results.tsv"
```

The diamond schedule finishes at tick 6 and exits 0. An empty request prints
`INVALID` and exits 2. The Build binds all six hosted targets.

Input storage belongs to the private named `Input` record; state edges use
ordinary record loans. `validation/reproduction` retains the independently
witnessed bounded-byte state-loan compiler gap on the recorded main base.

The 53 input/output fixture pairs (41 distinct requests) and `data/expected.json` were independently
frozen before Omega execution. The frozen oracle examines 82,387 start vectors. It includes a
greedy-order trap (optimum 9), parallel and bottleneck diamonds, reversed task IDs, endpoint
sharing, deterministic ties, three-way capacity contention, zero-resource precedence, a 20-tick
horizon, zero demands/capacities, zero tasks, cycles, excess demand, 24 deterministic variants and
invalid inputs.

To replay the full corpus with Psi, pass each `data/*.input` as a separate
`--input`, use a fresh `--outputs` directory, and set
`--psi-work-budget 10000000`. Compare each case’s captured stdout and exit
with `data/expected.json` and check that stderr is empty.

The source-invalid control passes 21 where `validate_start` requires
`0 <= start <= 20`. Check its Build so the program receives its declared
system dependency and the checker reaches the call.

```sh
omega --check --target linux_x86_64 "$sample/intended_invalid/build.omg"
```
