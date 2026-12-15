---
name: source-integration
disable-model-invocation: true
description: Use only when the user explicitly requests source-integration. Connect the Omega-written compiler in source/ end to end, batch related edits and builds, and measure progress with real programs.
---

# Source integration

Choose one acceptance program and batch its controls and neighbors.
Keep testing the original command and expected behavior across batches. Follow
[AGENTS.md](../../../AGENTS.md) for isolation, claims, verification and landing.

## Plan from the result backwards

Read the [integration inventory](integration.md) before choosing a batch.
Compare its revision with the worker using `git diff --name-only <revision> HEAD -- source source-rust samples`.
Refresh affected rows by tracing from the executable or interpreter result
through every consumer to the original input. Include both command routes,
their shared dependencies and any gaps after the first refusal. A Build
dependency alone proves neither a live caller nor working behavior.

Choose the earliest unsatisfied prerequisite shared by the most blocked
cases. Prefer wiring existing producers. List the affected inputs, owner,
representation, consumers, passing and refusal cases, and expected outputs
before editing. Keep one acceptance program until its original command
passes. Run the other cases in the same batch to expose regressions.

Choose the cheapest check that can disprove the change, in this order.

1. Inspect callers and compare signatures with the specification and Rust.
2. Reduce uncertain contracts to passing and failing controls.
3. Run the affected package groups and then the nearest subsystem consumer.
4. Build the hosted CLI once and reuse it across the acceptance matrix.
5. Run the unfiltered comparison on the designated host for parity claims.

While builds run, trace independent callers or prepare fixtures outside the
active inputs. Preserve the cache. Consolidate upstream changes before the
landing pass and check the changed files against transitive inputs including
manifests, library, compiler, target and flags. Rebuild when uncertain.
Always rerun affected builds and tests after rebasing as AGENTS.md requires.
Record any scoped graph separately from a full product build.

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
Keep `source/application/commands/build_command.omg` as implementation source.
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

## Find the first broken handoff

1. Start new work at the verified `origin/main` revision per AGENTS.md.
   Check what changed since the last run before choosing a handoff. Identify
   the Rust reference binary and the hosted binary built from `source/application`
   by absolute path. Record which one produced each result.
2. Choose the requested program. For an open-ended first run, start with
   [standalone](../../../samples/programs/basics/standalone/main.omg) for `run`
   and its [Build root](../../../samples/programs/basics/standalone/build.omg)
   for native publication. Expect exit 0 and empty output. Follow it with
   [process_exit_binding/build.omg](../../../samples/spec/language/process_exit_binding/build.omg)
   when testing providers. Pass this Build root to both `run` and `build`.
   Its `system` dependency supplies the console and process exit services.
   Running the sibling `main.omg` alone fails during dependency resolution.
   Expect `before` followed by a newline, empty stderr and exit 35.
3. Trace the hosted entry through the actual callers. Work backwards from
   the first missing result to the producer that owns it. Name the input,
   output and next consumer. Compare with the corresponding
   [source](../../../source-rust/subsystems/compiler/source-to-psi/driver/driver.rs)
   or [native](../../../source-rust/subsystems/compiler/psi-to-native/driver/driver.rs)
   driver in Rust. The [spec](../../../wiki/spec/) defines expected behavior.
4. Prove the boundary by feeding the producer's result to the real consumer.
   For example, a publisher can reproduce its own byte length and hash while
   the interpreter cannot admit the module. Check entry selection and execution
   using the published program. Keep Build admission and the lowered checker
   on the path. Never substitute Rust output for missing hosted output.

## Batch one shared fix

- Group failures by the earliest missing fact. Edit its producer, representation,
  consumers and tests together. Include a valid case and a near-identical
  invalid case that must fail at the responsible obligation. Keep unrelated
  changes separate. Format all touched Omega files together. If a contract
  is uncertain, test that boundary before spreading the change across callers.
- Reuse one compatible release Rust compiler for Omega-only edits. Set
  `OMEGA_LIBRARY_ROOT` to the worker's `source/library`. Build each affected
  product once for the same inputs, target and settings. Reuse it across
  cases. Rebuild the hosted CLI when its inputs change. Avoid launching
  concurrent builds against the same output directory.
- Before compiling, collect the positive case, refusal and nearest consumer
  test for each changed handoff. Group them by Build root, mode, target and
  settings. Pass repeated `--group` flags in one invocation per set. When
  native comparison is required, `build --compare-tests` already runs both
  engines. Skip a duplicate `run --tests` for those same cases.
  Check that each requested group ran. Read all failures before editing again.
  Stop a runaway build. Split by dependency and retain the original check.
- Once the boundary passes, rerun the original command with the hosted binary.
  For native work run the emitted executable on its target. Check exit or
  crash, stdout, stderr and declared outputs against expectations, then compare
  with the reference. Verify that refusal produces no usable artifact.

For example, from the worker root on Linux, set `RUST_OMEGA` to the absolute
path of the release reference compiler and `HOSTED_OMEGA` to the freshly built
[hosted CLI](../../../source/application/README.md). The first command checks
the frontend in isolation. The second tests the public path.

```sh
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
time timeout 120s "$RUST_OMEGA" run --tests --group ResolvePipelineTests::run \
  source/subsystems/compiler/source-to-psi/build.omg < /dev/null &&
time timeout 30s "$HOSTED_OMEGA" run samples/programs/basics/standalone/main.omg < /dev/null
```

Use another `--group` for a relevant neighbor. Use `build --compare-tests`
for registered native/Psi comparisons. A green frontend group proves only
the paths it exercises. Report separately if the hosted check did not run.

## Verify all samples against Rust

Use focused checks to iterate. Reserve **verified** for the full, unfiltered
[sample gate](../../../wiki/development/testing.md#sample-check-gate) on
the target host. Run it on the designated VM with a fresh report path.
For example, on Linux x86-64 run

```sh
timeout 2h mbx xtask sample-gate --compare-hosted --target linux_x86_64 \
  --out build/sample-parity-linux_x86_64.json < /dev/null
```

- Every sample Rust passes must pass with the Omega-written compiler at the
  same revision, target and inputs. Compare by sample path and role. Include
  expected refusals and check-only cases. Report Rust failures separately.
  A shared failure still leaves the gate red.
- For each runnable application, require the hosted CLI to build a fresh
  native executable. Launch the exact file named in its build report on
  the target host. Check termination, stdout, stderr and declared files
  against expectations, hosted Psi and Rust. Keep the executable path and
  run evidence. `omega run` alone proves only interpretation.
- Require a successful gate and a complete report with `filtered: false`
  and `hosted_sha256`. Report matches over Rust's passing set, failed or
  missing paths and the number of native programs actually run. List
  unavailable targets and cases without an oracle separately. If a required
  run is missing, report partial progress and the first gap.

## Measure only what changes the next decision

Record the revision, target and commands once in the task or PR. For each batch
add one line with the last boundary proved, first failure, build count and
elapsed time. If builds dominate, combine compatible cases. If execution
dominates, keep one reproducer per failure until the fix is ready to verify.
A single bounded run can locate a failure. Repeat measurements only when a
timing difference would change the plan. Compare the same cases, host,
compiler, settings and cache state. Keep cold and warm results separate.

## Investigate the second failure in a family

Count separate attempts that fail at the same handoff for the same missing
fact, contract or resource. Several diagnostics from one build count once.
On the second occurrence, investigate the root cause before another full
build, even when the program or error wording changed.

1. Compare both attempts. Reduce the first failing handoff to a small case
   and a passing control. Vary one input at a time until the failure follows
   the change. Trace the missing fact to its producer and check the real
   consumer. Distinguish a confirmed cause from an open hypothesis.
2. Update this skill in the same work session. Add or refine a short rule
   that tells the next run how to recognize and isolate the family. Cite
   the evidence in the task or PR. Keep logs and temporary fixes there.
3. Continue the original task. Batch the shared fix and its regression cases,
   rerun the positive and refusal controls, then retry the original command.
   The skill edit alone does not finish the integration.

For a repeated call-contract refusal, keep the predicate and callee fixed.
Compare direct parameters, aliases and slices. Slice one operand at a time
and check which obligation fails. Keep an unguarded twin that must refuse.
See the [hosted output path investigation](https://github.com/CathedralOS/Omega/pull/16895).

At the first failure record the owning boundary, missing fact and a minimal
control. At the third occurrence revisit the architecture before retrying.
Check whether the producer can express the required fact at all. Retain a
regression test when resolved and update the inventory with the evidence.

For explicit Build refusals compare a direct file, an authored Build selecting
a renamed machine and a twin missing the third `Build::bind` argument. Check
the stage that refused each one. A later publication error can conceal an
accepted malformed binding. A profile mask cannot select a machine.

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
