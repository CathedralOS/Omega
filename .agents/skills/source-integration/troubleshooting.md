# Troubleshooting source integration

## Scoped builds

For scoped builds, start from the exact worker revision and apply only the
intended dependency or probe omissions to that copy. Never copy old source
files to restore a scope. Compare the staged tree with the worker before
compiling. Check every changed hunk against the intended omissions, retain
new dependencies, and confirm edited implementations are identical with
`cmp`. Record the source commit used to generate the scope separately from
its eventual merge commit. If a call signature fails, compare the caller
and callee against the same checkout before editing either. See the
[resolver mismatch investigation](https://github.com/CathedralOS/Omega/pull/16944).

When scoping manifests, confirm a free Build declaration in each candidate.
Include generic declarations such as `source/library/system/build.omg`.
Keep the [project runner](../../../source/application/project_build/project_build.omg)
as implementation source.
The [shared planner preflight](https://github.com/CathedralOS/Omega/pull/16958)
caught its former name `build.omg` being replaced by a filename-only filter.

Check implementation imports even when every manifest in a package is
unchanged. Compare `git diff -U0 <last-scoped-revision> HEAD -- source`
for added `use {package}/...` lines. Match each reachable import against
the consumer's staged direct dependencies. Restore all missing edges from
the current checkout together. In [the hosted entry check](https://github.com/CathedralOS/Omega/pull/17024),
lowering started importing `stage05_typing_types` and checking imported
`stage06_effects`. Both were already declared in the full manifests and
absent from the previous scope.

## Build input probe

When the hosted CLI fails before executing a Build, start with the
[Build input tests](../../../source/subsystems/compiler/build/inputs/build_execution/build-execution-inputs/build_execution_inputs_test.omg).
Run them from the worker root with the release Rust compiler.

```sh
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
timeout 2400 "$RUST_OMEGA" run --tests --group BuildExecutionInputsTests::run \
  source/subsystems/compiler/build/inputs/build_execution/build-execution-inputs/build.omg </dev/null
```

These cases exercise source selection, import reachability and typed
candidates. To check how the CLI uses those records, follow
[`build_sources`](../../../source/application/project_build/build_sources.omg)
from `prepare` to `resolve_entry` and `type_entry`. Compare the retained files
and imports with the [batch driver](../../../source/subsystems/compiler/source-to-psi/driver/source_batch/).
File IDs index the prepared file list. Byte offsets are local to each file.
Rerun the failing command to verify the project.

### Historical two-case probe

The [original probe](assets/build-inputs/probe.omg) measured the installed
prelude with an assignment and then a local binding. It uses the workspace
and batch imports from the older tree. To reproduce its counts, use the
[original setup instructions](https://github.com/CathedralOS/Omega/blob/cd181f8de4986bc1beee5ec2e06bcb54a187d664/.agents/skills/source-integration/troubleshooting.md#build-input-probe)
with the recorded source revision.

At `66648a06c73`, both cases selected 25 files and 34 imports. Both
stopped at 512 symbols in memory/layout.omg with 432 names and spare name
bytes. The scoped build took 152 seconds on Linux x86-64 using alpha.5.
The full CLI attempt exhausted virtual memory. The scoped source-to-Psi
package included parsing, resolution and typing, with later stages and
unrelated tests omitted. See [the shared limits](https://github.com/CathedralOS/Omega/pull/17277).

## Concurrent changes

Check the actual files. A claim can predate a draft PR or cover a parent
directory. For a batch, save one claims response and query it for each
path. In a warm POSIX worker with jq, the following example also finds
claims below a directory.

```sh
set -o pipefail
path=source/application/project_build/build_sources.omg
timeout 60 ./target/release/xtask claims status </dev/null |
  jq -r --arg path "$path" '.claims[] | select(any(.paths[]?; . as $p |
    $p == $path or ($p | startswith($path + "/")) or ($path | startswith($p + "/")))) |
    [.item, .ticket, (.note // "")] | @tsv'
git log -3 --oneline origin/main -- "$path"
```

An empty result after a failed command proves nothing. Compare the matching
diff and the planned acceptance. Claims are informational. When a peer is
wiring the same caller, use that time to exercise its next consumer or add
a missing control. After a long run, fetch main and use
`git log --oneline "$tested"..origin/main -- "$path"` with the recorded base.
If the same change landed, compare the guards and tests before keeping any
local edits. Check the exact failure on the merged code.

For example, [the hosted import change](https://github.com/CathedralOS/Omega/pull/17257)
also checks for a dropped selection and short import counts. It superseded
[the overlapping draft](https://github.com/CathedralOS/Omega/pull/17254).
The older CLI then reported duplicate declarations in memory/access.omg.
[Overload indexing](https://github.com/CathedralOS/Omega/pull/17248) had
already changed that lookup. Test the updated combination first.

## Repeated failures

For a repeated call-contract refusal, keep the predicate and callee fixed.
Compare direct parameters, aliases and slices. Slice one operand at a time
and check which obligation fails. Keep an unguarded twin that must refuse.
See the [hosted output path investigation](https://github.com/CathedralOS/Omega/pull/16895).

At the first failure record the owning boundary, missing fact and a minimal
control. At the second occurrence investigate the cause and update this
skill before retrying.
Check whether the producer can express the required fact at all. Retain a
regression test when resolved and update the inventory with the evidence.

When a long application test traps on both engines, use one temporary Omega
entry that logs each assertion before evaluating it. Keep the input and the
original order. Stop at the first failed assertion and reduce its producer.
Splitting a long shared prefix across registered tests repeats the expensive
work. In the saved entry investigation eight prefixes exceeded 900 seconds
without a result. `build --tests` can schedule both engines. Use a scoped
`build --no-opt` executable for diagnosis and rerun the unchanged acceptance
through `build --compare-tests` after the fix.

If native passes and Psi exhausts its work budget, inspect repeated source
projection and publication before splitting the test. Reject duplicate
targets before projection. Registered tests use TEST_PSI_WORK_ALLOWANCE
in source-rust/subsystems/compiler/build/planning/registered_tests/psi.rs.
Even `run --tests` uses that fixed allowance. For a separate measurement,
bind a temporary main to the unchanged test with its normal buffer setup.
Use `omega run --keep --psi-work-budget <units>` on that application and
read work_used from the retained report. Report separate runs as such.
Only claim comparison when `build --compare-tests` passes.
A single saved artifact test crossed the allowance again when publication
started carrying the real inherited signatures. Keep inspection and absent
target refusal together. Emit both installed images from one retained
artifact in the other case so a fresh publication cannot hide a mismatch.

For explicit Build refusals compare a direct file, an authored Build selecting
a renamed machine and a twin missing the third `Build::bind` argument. Check
the stage that refused each one. A later publication error can conceal an
accepted malformed binding. A profile mask cannot select a machine.

If unrelated projects fail on the same installed file, reduce to a product
assignment. Check which files the current prelude admits. Parse the first
failing file independently and measure every full table before resizing.
An incomplete parse may have no token position. For example, the first
line of numeric_policy.omg was reported when the parser had retained 74
roots. [The page counts](https://github.com/CathedralOS/Omega/pull/17214)
show several tables needed more room. Test exact fit, overflow and reuse.

Before increasing a file table, search its consumers for the old numeric
bound in helper contracts. Follow the actual array through each call.
For example, generic parameters share a file page, while one declaration
has its own binder limit. [Binder collection](https://github.com/CathedralOS/Omega/pull/17243)
used 128 for the page even after the caller checked its actual length.
Keep the declaration limit independent. Run the consumer's final-slot
and one-past-end tests at both sizes before paying for a hosted rebuild.

When valid Build files repeatedly fail name lookup, keep one compiled CLI.
Run the same project with just the product assignment, then add a single
binding to a local machine, then use the imported machine. Compare the first
failing source location on run and build. The local case removes the import
from the question. A failure in the installed declarations needs its own
file ID and span. Never attribute that offset to the authored file.

Check name storage separately from visibility. The original 4 KiB table
could not hold the installed declarations. After [the capacity change](https://github.com/CathedralOS/Omega/pull/17173),
a product assignment passed resolution while a local binding still failed.
Trace the call in resolve_syntax.omg and the designated operands in the Rust
call_and_product_selections/build_selections.rs. Preserve their exact owner,
target and occurrence. The planner's syntax checks cannot authorize a call.
Compile a focused test for this handoff before rebuilding the hosted CLI.

For a missing prepared domain theory on `Run`, reduce the application to
`size_of::<|run|::Run<Workspace in Other::Storage, Workspace>>()`. Keep
the workspace fixed. Compare a domain owned by Workspace and a generic
`domain<T> T::Placement` against the unrelated owner. Check the consumer
with the correct domain and retain any remaining diagnostic issue separately.
See the [rewrite workspace controls](https://github.com/CathedralOS/Omega/pull/16958).

For target binding failures, vary only the slot on the same target. Compare
`linux_x86_64::ProgramEntry` with the unqualified owner and with
`linux_x86_64::PhysicalEntry`. Check planning diagnostics on both commands
and the absence of an executable. An eventual nonzero exit alone cannot
distinguish invalid slot rejection from an unrelated later failure.
For multiple bindings, use the same machine name in two files. Verify
the exact slot and symbol returned for each occurrence and require empty
results after any subsequent refusal. See [driver settlement](https://github.com/CathedralOS/Omega/pull/16981).

When moving a guard out of nested transitions, move the complete expression
including both the branch and transition delimiters. Check parameter commas
and each forwarding call, including final arguments without a trailing comma.
Run `omega source format` on the batch and inspect `git diff -w` before
compiling. Formatting can hide a changed branch under indentation churn.

After an interrupted compile, a busy build directory can reflect an abandoned
`.omega-occupant`. Compare the recorded root, host and PID with the stopped
job. Only move that exact marker aside after confirming the local process
exited and the marker still belongs to it. Preserve live or uncertain locks.
Retry just the affected packages and keep completed comparisons.

If a package exhausts memory before printing a test plan, compare its
direct consumer with the full facade under the same memory limit. Filtering
test groups can still load the entire dependency graph. Trace broad
`Build::dependency` edges through implementation and test imports and check
their history. In [host requests](https://github.com/CathedralOS/Omega/pull/17007),
the checked-request test and publisher moved out in 74f9ad7ff97 while
the dependency on the whole Psi package remained. Vary one edge, preserve
the registered groups, then rerun the unfiltered package and its consumer.

For a recursion refusal outside a terminal position, inspect the recursive
call's enclosing expression and any trailing semicolon. In the Build
collectors, `append(...) && scan(...)` failed even with a decreasing index.
Branch on the append result and return the recursive call directly from
the success arm. A final `fill(...);` in a test helper also leaves an
implicit return after the call. Check the collector package before starting
the full source driver and retain both exact-capacity and overflow cases.
Check every recursive call in the batch before launching comparisons.
For example, the ABI collector, writer and parameter comparison each
ended in a boolean conjunction. Only the first refusal surfaced in both
saved application test plans. Search for the recursive machine name in
the entire expression, including the last line of a multiline condition.

When a source selection diagnostic says "without direct dependency
authority", read the selected declaration after the requester in the
diagnostic. Check the package that owns each accessed field, including
fields reached through another package's type. In the [prelude catalog
check](https://github.com/CathedralOS/Omega/pull/17077), accessing
`SourceFile.source_id.index` needed a direct dependency on source-text
for `SourceId::index` alongside custody for `SourceFile`. Keep the access
unchanged and rerun the smallest consumer with that edge restored.

For a second range addition that fails with "operands' bounds exceed the
carrier", reduce it to immutable slices. In [Build prelude assembly](https://github.com/CathedralOS/Omega/pull/17094),
guarding `length <= capacity - start` proved `start + length` for a direct
offset. With `start = offset + path.length` the same guard failed, even
without intervening writes and with the operands reversed. Pass each start
to one checked append operation. Check the start and remaining space there,
then form the slice and return its end. Confirm an unguarded twin still fails
and test refused capacity with the original selection unchanged.
For two spans that share a base, check and relocate each span in one helper.
In installed entry publication, a combined guard proved the first addition
but lost the second. Check for empty spans before committing either row.
Keep a refused input in the test and confirm the name pool is unchanged.
When a saved byte slice loses its bound across a mutable call, create the
slice inside one checked helper taking the immutable retained record.
A package --check can skip registered bodies. Confirm every expected test
was scheduled before treating a successful package check as test coverage.

When trimming a temporary parser manifest, retain whole dependency
statements. A nested `Build::dependency(builder, ...from_source(...))`
needs both closing parentheses. A standalone `from_source(...)` needs one.
Matching only the path line lost a delimiter in the prelude probe, and a
global suffix edit broke the bundled system declaration. Require a successful
`omega source format` before starting the probe.

Batch independent Omega comparisons alongside Rust work. Serialize Clippy
and Rust tests sharing a target directory so a blocked process does not spend
its test timeout waiting for the build lock. Check the lock message and
compiler progress separately before treating a timeout as a test failure.

When a previously small stage acquires many new imports, compare every
production file reached from that stage with its current manifest before
reusing an old dependency list. At `cc1b124ba53`, the type checker's
manifest was unchanged but its implementation and three local helpers
used all 23 declared dependencies. The old scope kept four and first failed
on `stage03_access_borrow_factory`. Restore the current manifest as a unit
when every edge is live. Check the changed import set even if the stage
lies outside the files edited for this batch.

Check virtual memory and resident memory separately when a hosted build
reports an allocation failure. Inspect VmPeak and VmHWM in /proc/<pid>/status
and memory.events in the cgroup. In the scoped Linux build at `3e55bd9221b`,
a 15,100,000 KiB address space limit allowed a peak over 14 GiB virtual
while resident usage peaked near 11 GiB during compilation. Leave room for
the host and other jobs. Stagger large builds if their peaks would overlap.

For a focused test that exceeds memory before scheduling, inspect what the
test's imports pull in. The selected-source tests used a single forwarding
function from the full compiler entry. Keeping that function unchanged and
limiting the temporary graph to parsing and resolution ran four comparisons
on 278 source files. Verify both test files and implementations with `cmp`
and record this as scoped evidence. The full hosted build remains separate.

## Return promises

Check the callee by itself first. Pair a return of 68 with a return of 69
under `ensures result < 69u64`. If both pass, inspect the clause traversal
from resolution through every normal exit. A bare source name can have one
path segment. Check for a parameter shadowing `result` before binding the
return subject. If both fail, separate lookup, typing and proof refusals.
Then hold the returned value fixed and change only the promised limit at
a caller that subtracts the result from 68. Run
`--group driver::source_batch::tests::contracts::ParameterBoundsTests::run` and give separate
failure cases distinct test names so a trap identifies the failing program.

## Exact casts in large functions

On alpha.5, the u32 argument limit in `type_build_selection` failed even
after naming the u64 sum and guarding it against 4294967295. The same
guard and local cast passed in a small function and removing the guard
made that function fail. Check both cases before changing arithmetic.
Keep the original overflow refusal and use a helper that checks the
same immutable value immediately before its exact cast. A clamped value
must never admit an invalid range. Recheck the full caller as well.

For repeated subslice failures after a boolean assertion helper, isolate
the helper from the field access. On alpha.5, a helper with
`ensures condition` accepted the boolean argument but did not establish
the underlying range for a subsequent slice. The direct-field and
local-length variants both failed with the helper and both passed inside
`transition length <= input.pool.length`. Reversing the comparison still
failed. Guard the slice once and reuse that bounded view for both names.
