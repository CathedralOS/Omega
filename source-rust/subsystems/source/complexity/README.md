# Inspecting logical work

A short call inside a traversal can hide another traversal. The opt-in
`omega source complexity` report follows the selected entry in published Psi
so developers can see which calls multiply work. It has no role in checking,
optimization, admission or execution.

## Running the report

From the repository root, build with `mbx build --release -p omega` and run

```sh
root=source-rust/application/tests/fixtures/complexity/valid/traversal/build.omg
target/release/omega source complexity "$root"
target/release/omega source complexity --machine pairs "$root"
target/release/omega source complexity --machine repeated --budget 1000 "$root"
target/release/omega source complexity --machine single "$root"
target/release/omega source complexity --machine borrowed "$root"
```

Use `--target` to select the build environment. Argument numbers start at
one in the runtime scalar signature. In `repeated`, the first is records,
the second owners. The outer scan calls `lookup`, which calls `search`.
Their input ceilings give 16 × 32 potential visits. In `single`, both calls
are outside any loop. In `pairs` the inner scan starts with one fewer item
than the current outer counter. The resulting 15 + 14 + … + 1 visits give
at most 120 unordered index pairs. This says nothing about equality of the
items themselves. Borrowing a slice supplies no maximum length.

For a whole shared input, `length(view2)` means the length of the second
structural parameter in the published entry signature. These positions
are separate from scalar argument numbers. Whole copies, calls and block
transfers preserve the input position. In `runner`, switching the inner
bound from the second input to the first changes the product from
`length(view1) × length(view2)` to `length(view1) × length(view1)`.
Holding the second input fixed makes the first product linear in the
first length and the second quadratic. These are traversal ceilings.
The executed work can be lower, for example after an early match.

## Comparing revisions

Use the same executable and flags for both trees, with the earlier root
as the argument to `--compare`. For example, from the newer checkout run

```sh
p=source-rust/application/tests/fixtures/complexity/valid/traversal/build.omg
target/release/omega source complexity --machine repeated --compare "../previous/$p" "$p"
```

The command publishes each root separately and prints both reports. Exit 0
means identical numeric or symbolic evidence. Exit 1 with `Review required`
indicates a change or incomplete evidence, including unsupported inputs,
waits, estimates, exhaustion, truncated attribution and traversal inputs
whose origins could not be traced. An operation-local length or unknown
callee scalar can still appear in a ceiling. Its local ID cannot establish
that the same input supplied it on another revision. A failed publication
keeps its own diagnostics. The comparison includes entry and local operation
IDs, so renumbering can prompt review. It ignores exploration steps. A higher
ceiling alone does not establish a runtime regression. Without `--compare`
an unknown report remains a successful advisory query.

## Pull request reports

The [advisory workflow](../../../../.github/workflows/complexity.yml) runs on
open, updated, reopened and ready-for-review pull requests to `main` from
this repository. It skips drafts and forks. Open **Complexity advisory**
in Actions for the table and the seven-day evidence artifact. Required
admission runs independently. A busy or unavailable Linux x86-64 LAN
runner can delay or prevent a report. A missing report says nothing about
regressions.

The workflow builds the pull request's base commit once with `mbx`. Both
trees use that executable and its bundled library. This measures changes
to the selected programs. It cannot measure the effects of a proposed
compiler or bundled library change. For those, run each executable on
the same program and compare the reports and execution separately.

The five fixed entries are `pairs`, `repeated`, `escape_lines`, `runner`
and `main` in the traversal fixture. The job also selects up to three
changed baseline projects at `samples/programs/<group>/<project>/build.omg`
in shell glob order, using their default entry. New projects, deeper
projects and changes to dependencies outside those directories do not
trigger extra comparisons. This sample is deliberately small.

Use the two commits in `revisions` for local reproduction. With the two
trees in `baseline` and `candidate` and the release CLI built in `baseline`,
run the following from their parent directory. Omit `--machine` for the
default entry.

```sh
export OMEGA_LIBRARY_ROOT="$PWD/baseline/source/library"
p=source-rust/application/tests/fixtures/complexity/valid/traversal/build.omg
timeout -k 5 90 baseline/target/release/omega source complexity --target linux_x86_64 \
  --analysis-limit 250000 --machine runner --compare "baseline/$p" "candidate/$p" </dev/null
```

A dash means there is no numeric maximum to display. Check the raw
expressions, input positions, work schedule and call sites before drawing
conclusions. A change in coverage, an unavailable entry or incomplete
evidence needs separate investigation. The artifact keeps stdout, stderr
and exit status for each comparison. Compare measured work on fixed
inputs and profile representative runs before proposing an optimization.

Tracking is conservative. A backedge that swaps shared views can yield an
unknown result even when the views are unused. No report can authorize
a program, establish a proof or block a merge. See
[#14752](https://github.com/CathedralOS/Omega/issues/14752) for the
criteria to consider before proposing any enforcement.

## Shared calls and fixed inner counts

A report can reuse a completed call with matching argument facts, byte
lengths, analysis depth and enclosing traversal. Its checked contract and
work schedule are fixed by the published module. Each caller still pays
the callee's scheduled work. The bounded table retains no failures, and
a caller that needs traversal or cleanup attribution visits the body again
until the report has explicitly truncated its list of sites.
Repetition of a successful call can therefore cost fewer analysis steps
without changing the number of operations it represents.

The `escape_lines` fixture forwards a two-byte escape to a general copy
helper. A constant upper bound is reported as a fixed inner traversal.
The actual number of visits can vary. A per-site maximum includes every
enclosing traversal along the reported call path.
A variable length with an input ceiling still appears as a repeated
traversal. Exact byte lengths follow whole shared borrows and leaf copies.
A returning edge must preserve the known header lengths. Projected or
unknown inputs cannot acquire a constant from a prior call.

## Reading the result

The report sums scheduled operations and taken edges, including cleanup
machine bodies along the edge that invokes them. It maximizes alternatives
separately for returns, stops and paths back to a loop header. Only a
return continues in the caller. Unknown branch conditions and independent
path maxima can overestimate work. For a loop, the ceiling includes the
maximum cost of a returning backedge times the count, plus one exit path.
This conservatively uses a full rectangle even when pair visits shrink.
It can also charge an early exit after the maximum number of backedges.

The narrow traversal model accepts an unsigned counter tested against
zero and decremented exactly by one, or a strict upper test with a unit
increment. Each backedge must carry that step and preserve the remaining
unsigned parameters. One cyclic component per machine is supported. A
compound loop may yield a conditional estimate about visits. An estimate
never enters a work ceiling. Missing input maxima can leave a symbolic
expression. Unsupported recursion, indirect calls and missing provider
summaries leave the total unknown. Waiting requires a separate response
contract.

The default `--analysis-limit` is 250000 steps, capped at 2000000. It
covers graph rows, path visits, expression storage and copying facts
after publication. Branches copy only recorded lengths and view origins. Inserting or
removing a length charges for the entries shifted in the sorted table.
Calls and control-flow edges both consume nesting depth. A report crossing
80 levels restarts once on a dedicated 64 MiB stack with the remaining
steps and a hard limit of 512 levels. Exhausting that nesting limit has a
distinct diagnostic. Increasing the step budget cannot raise it.
Expression size and printed detail have separate limits. A truncated report
can show a ceiling but always requires review. This option
does not limit compilation or change a program's work budget.
An upper bound above `--budget` leaves the comparison inconclusive.
No result certifies elapsed time or discharges a proof obligation.

## Evidence available after publication

- The CLI can request the default entry with `CompileRequest::Psi` or a
  particular machine with `compiler::inspect`. Both publish a canonical
  artifact. Only its immutable `semantic_module()` is needed here.
- `TerminalModule::machine`, `TerminalMachine::block`, operation and edge IDs
  identify the exact executable subject. `module_invocation()` supplies direct
  targets and arguments. Terminator successors carry block arguments and
  edge-specific cleanup. `TerminalAffineCleanupAction::invoked_machine`
  identifies executable destructors. A provider candidate is no selection.
- `MachineContract` retains scalar declarations and requires propositions.
  The executable graph retains constants, comparisons, arithmetic and
  parameter transfers. `TerminalRankedScc::Natural` describes descent.
  There is no general published iteration count or maximum work summary.
  Missing extent bounds cannot be filled from a run.
- `WorkSchedule::CURRENT` prices operations and taken edges. The interpreter
  records `WorkUsage` under that schedule. Debug spans are optional and
  runtime scalar declarations have IDs, types and qualifications, without
  source parameter names. Keep machine-local IDs in attribution.
