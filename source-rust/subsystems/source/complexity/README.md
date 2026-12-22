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

## LAN VM advisory reports

Advisory cross-revision complexity reports run on the LAN VMs via
`./target/release/xtask vm complexity` (under `~/omega-agent/bin/vm-heavy`) or directly
via the pure-Omega [complexity runner](../../../../tools/complexity/README.md)
(`tools/complexity/build.omg`) with `omega run`. Required `admission` CI runs
independently on GitHub without compiling Rust or requiring self-hosted GitHub
runners. A missing report says nothing about regressions.

Build the baseline commit once with `mbx build --release --locked -p omega`.
Both trees use that executable and its bundled library (`OMEGA_LIBRARY_ROOT`).
This measures changes to the selected programs. It cannot measure the effects
of a proposed compiler or bundled library change. For those, run each
executable on the same program and compare the reports and execution separately.

The five fixed entries are `pairs`, `repeated`, `escape_lines`, `runner`
and `main` in the traversal fixture. The runner also accepts up to three
changed baseline projects at `samples/programs/<group>/<project>` via
`--extra`, using their default entry. New projects, deeper projects and
changes to dependencies outside those directories do not trigger extra
comparisons. This sample is deliberately small.

Use the two commits in `revisions` for local reproduction. With the two
trees in `baseline` and `candidate` and the release CLI built in `baseline`,
run either the [pure-Omega runner](../../../../tools/complexity/README.md) or a
direct single-entry comparison from their parent directory. Omit `--machine`
for the default entry.

```sh
export OMEGA_LIBRARY_ROOT="$PWD/baseline/source/library"
p=source-rust/application/tests/fixtures/complexity/valid/traversal/build.omg
timeout -k 5 90 baseline/target/release/omega source complexity --target linux_x86_64 \
  --analysis-limit 250000 --machine runner --compare "baseline/$p" "candidate/$p" </dev/null
```

A dash means there is no numeric maximum to display. Check the raw
expressions, input positions, work schedule and call sites before drawing
conclusions. A change in coverage, an unavailable entry or incomplete
evidence needs separate investigation. When `--out` is passed, the runner keeps
stdout, stderr and exit status for each comparison alongside `summary.md`.
Compare measured work on fixed inputs and profile representative runs before
proposing an optimization.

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
- See the [fact-rediscovery audit inventory](../fact_rediscovery.md) for the
  complete audit of facts derived locally in `complexity` and `analysis` and
  why each stays outside published Psi and the compiler TCB.

## Native memory and measured cases

A dispatcher can reach a loop whose bound is unknown before it reaches
the helper you changed. After a failed walk, Omega shares the remaining
analysis steps among the machines in the same published program. Each
helper starts with its own parameter requirements and fresh analysis
state. These bounds can overlap. Never add them to estimate the entry.
The comparison still requests review for incomplete entry evidence.

[Helper selection](helper_selection.rs) and its
[hosted counterpart](../../../../source/subsystems/source/complexity/helper_selection.omg)
match a complete published path or its final name. For `pkg::beta::work`,
`work` qualifies if unique. The partial path `beta::work` does not.

Use `--machine` to publish the desired product entry. Add `--helper` to
analyze one machine already in that publication with the full analysis
budget. Use its qualified path if the short name is ambiguous. The helper
report assumes one independent invocation. It cannot tell whether the
dispatcher took that branch. For example, from the repository root run

```sh
root=source-rust/application/tests/fixtures/complexity/valid/traversal/build.omg
target/debug/omega source complexity --helper pairs "$root"
target/debug/omega build --stats --target macos_arm64 --build-dir /tmp/omega-example "$root"
target/debug/omega source complexity --compare "$root" "$root"
```

### Reading a build

The native report inspects the published root body. Private adapters have
separate identities. The entry stack uses the compiler's physical stack
calculation. Its peak path shows the chain of simultaneously live frames.
A caller's live bytes at a call exclude the callee. Sibling calls can reuse
the same space. Hosted frames can add an unknown amount. Frame size and
the largest local slot describe reservations per invocation. Borrowed view
parameters refer to storage provided by the caller. These counts cannot
predict process RSS.

For AArch64, a native block starts at the displayed function-relative
byte offset. The Psi block list uses emitted source attribution where
available. A cycle number identifies a member of the corresponding
control-flow component. It does not establish dominance. Optimizations
can combine several sites or remove their provenance. Source coordinates
are source IDs and byte ranges when retained.

Load and store buckets count static instructions transferring 1, 2, 4,
8, 16 or 32 bytes each. A pair counts once. For example, sixteen 4-byte
stores and four 16-byte stores both issue 64 bytes per complete pass.
Only uninterrupted stores at fixed offsets on one unchanged base yield
a distinct-byte count. Unknown forms are counted separately. An adjacent
identical store or load written straight back is a review candidate.
Observable writes may still be necessary. Zero stores use integer zero
registers. Local backward branches over such a store flag possible
repetition, including loops inside one lowered operation. The selected
copy, clear and temporary site counts describe compiler operations. One
site can expand into many instructions.

### Comparing observations

Source batch interpretation with `omega run --inputs inputs --outputs results build.omg`
adds a program fingerprint and observed conditional edge rows to each
`*.psi.work.tsv`. A branch row gives machine, Psi block, edge and execution
count in that order. These counts cover successful charges in the root
program. Component programs and contained saved artifacts do not
contribute rows. Use matching fingerprints when looking up sites.
Native and Psi block numbers are independent.

For native timings, run the comparison without measurements first. Copy its
six tab-separated enforceable identity header lines (`format`, `target`,
`compiler`, `selection`, `psi`, and `optimizations`) verbatim to the top of a
TSV file. Legacy single-line `pair` headers are rejected. Append a `binaries`
line containing the non-zero 64-character lowercase hexadecimal BLAKE3 digests
of the baseline and candidate executables, single-line `declared_hardware` and
`declared_environment` metadata lines (non-empty, free of control characters,
at most 512 bytes each), the column header, and one row per distinct workload.
This illustrative file uses 32 observations per build:

```text
format	omega-complexity-measurements-v2
target	linux_x86_64
compiler	<compiler_identity_blake3_hex>	<omega_version>	<omega_commit>
selection	entry	app::main[m1]	app::main[m1]
psi	<baseline_psi_fingerprint_hex>	<candidate_psi_fingerprint_hex>
optimizations	<baseline_opt_selection_id_hex>	<candidate_opt_selection_id_hex>
binaries	<baseline_binary_blake3_hex>	<candidate_binary_blake3_hex>
declared_hardware	x86_64 8-core 32GiB
declared_environment	linux 6.8 performance governor
case	n	a1_ns	b1_ns	b2_ns	a2_ns	a_cycles	b_cycles	a_ref_ns	b_ref_ns	aa1_ns	aa2_ns
ramp	32	20000	22000	22400	20000	80000	88000	9000	9000	20000	20100
```

Use equal sample sizes in two passes, baseline then candidate and
candidate then baseline. Supply each pass's mean elapsed nanoseconds,
pooled mean cycles for each build, and pooled mean times for an
unchanged reference workload on each side. The last two fields are
means from a separate comparison using the same baseline binary on both
sides. Keep the raw timings and binary identities. Omega strictly enforces
the `format`, `target`, `compiler`, `selection` (`entry` or `helper` plus
the baseline and candidate entry identities), `psi`, and `optimizations`
lines against the active comparison. Each identity includes the path and
machine ID shown on its report's `Entry` line, such as `main.omg::lookup[m33]`.
An absent entry is `none`. Passing `--baseline-binary <file> --candidate-binary <file>`
computes BLAKE3 over both files and refuses any digest mismatch. Without
those flags, the declared binary digests are marked producer-declared and
unverified. Hardware and environment metadata cannot be verified by Omega and
are always printed explicitly as producer-declared (unverified by Omega).

Run `omega source complexity --compare before/build.omg --measurements cases.tsv --baseline-binary before/app --candidate-binary after/app after/build.omg`
(or omit both binary flags to screen with producer-declared binary digests).
The measurement file limit is 4 MiB. A regression requests review even if logical
work is unchanged. The screen requires a baseline and control of at
least 10 µs, a control difference below 5%, the same elapsed direction
in both passes and at least 5% change in that direction in pooled elapsed
time, cycles and elapsed time divided by reference time. A zero mean
leaves the case unresolved. These descriptive thresholds give no
statistical guarantee. Keep sibling inputs separate to see mixed results.
