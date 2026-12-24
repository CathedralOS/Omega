---
name: source-integration
disable-model-invocation: true
description: Use only when the user explicitly requests source-integration. Connect the Omega-written compiler in source/ end to end, batch related edits and builds, and measure progress with real programs.
---

# Source integration

### Check the installed policy before publishing its ID

Copy both [installed policy probe](assets/installed-policy/) files into
`source/application/project_build/source_to_native/` in a disposable copy,
replacing only that copy's build manifest. From the copy run

```sh
root=source/application/project_build/source_to_native
timeout 1800 omega build --no-opt --target linux_x86_64 "$root/build.omg" </dev/null &&
timeout 120 "$root/build/omega-program" </dev/null
```

Read selection, binding, machine count and checker verdict separately.
The probe prints diagnostics and can exit successfully on a refusal.
Require a bound entry, a nonzero program entry, admission and all machines
checked before continuing to publication. The probe runs on Linux x86-64 and checks all six hosted profiles. It does not execute target images.

For each admitted program, compare the number of structural types, fields,
cases, translated machines and operations against the previous revision.
These counters describe partial work, including on refusal. Read the error
code in [the publisher](../../../source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/publish_canonical_psiart.omg).
A buffer refusal needs a larger output slice before diagnosing the program.
Pass the checked row and source symbol to `publish_checked_callable`.
An empty entry name can select the last machine. Require nonzero written
bytes, zero publication error and a matching entry before counting even
a standalone policy. The application still has to bind the policy to its
own published machine and the schema's required signatures.

For a repeated publication refusal, trace the failing instruction in a
disposable copy. Distinguish the lowered slot from the number of emitted
operations. For an invalid cast operand, check whether its source is a
scalar or a structural place. A byte qualification needs the field's domain
from typing and proof over the decoded literal. Keep its original place.
Recheck with the unchanged publisher after removing diagnostics.
Centralize prerequisite checks. When several builds fail in one imported
package, check that package alone on the unmodified base with the same
compiler and library. If the base fails too, compare with a compiler built
from that base before changing unrelated proof guards. Resume the larger
batch once the shared package passes.

For a missing call target, compare the forwarded specialization with the
lowered helper body. For a rejected case constructor, check that the
calling declarations supplied the case and payload rows before lowering
either machine page. If a local still lacks a default, inspect the declaring
page's resolved types and field bounds. Equal syntax indices in the provider
and calling files can refer to different types. Prepare the predicate
constants on the declaring page too. A bound row alone may carry an
unresolved obligation. For the installed RegisterSet, verify that the
upper bound on register_count is inclusive at 64 and the enclosing
BoundaryEntryPlan has a proved default. If a valid write of 25 fails,
inspect those facts before changing the checker.

## Work backwards from native output

For reverse integration start at the last requested stage. Trace the actual
CLI writer to its producer for each image format. Feed the same checked Psi
to each applicable target and pair a successful image with a one-byte-short
output slice. Check the specific refusal, zero published length and untouched
output before moving upstream. Compare each format separately. A passing ELF
case cannot establish that PE or Mach-O forwards the same failure. Keep the
last passing consumer in the next batch and replace its input with the real
upstream producer. Record cross-target byte checks separately from execution.

After rebasing, compare changed source imports as well as manifest edits.
A newly used dependency can already exist in the repository manifest and
be absent from a previous projection. Restore each affected package’s direct
edges before checking it. Count only results that passed on both engines.
Both engines crashing can also print `comparison agrees`.

Derive each temporary manifest from its own root. For all retained packages,
keep the original direct dependencies between them, even without a matching
import. Accessing a field through another package can require its declaring
package. For example, compiler_build reads BuildSourceSelection.source_id
through the planner and needs
[inputs/source/anonymous-owner](../../../source/subsystems/compiler/build/inputs/source/anonymous-owner).
Verify every retained path exists before compiling the group. Include the root in this check.
The application test reads BoundFramedMachineProgram.admitted through the
backend workspace and needs a direct bound-framed-machine dependency.
For ParameterBoundsTests the lower_source_batch walk reads SourceId.index,
so the source-to-psi root must keep its direct foundation/source-text edge.
Compare the original direct edges whose endpoints remain against the scoped
manifest after adding the test registration and provider grants.
Preserve provider selections, bindings and bundled grants in dependency
manifests. For the CLI, keep the
[host CPU providers](../../../source/application/execution/host_cpu/build.omg).
The HostCpu::capture implementation needs Build::select_provider even when
every imported file is present.

Before launching native comparisons for a changed shared implementation,
run `omega --check <build.omg>` on the affected package and scoped consumer
in one batch. Inspect the exit codes and first errors before paying for both
native builds. A timeout before a test plan can mask a source refusal. The
codec check found non-tail recursion in a Boolean chain at this step. Use
a final transition arm for recursion, keep its decreasing measure and all
refusal branches, then rerun the same checks. A passing check still needs
execution through both Psi and native.
For a one-based machine or block ID, guard both ends before subtracting
one. A test assertion without an `ensures` clause does not transfer that
range to the following access. Use a branch that exits on invalid input.
For a suffix before a delimiter, check the end before subtracting one,
then check the resulting position against the suffix length. A single
strict comparison can leave the second subtraction unproved in the
codec and every application importing it.

When two checks fail creating package review sessions, check disk space
and inode availability at the temporary path. Concurrent builds copy
dependency inputs into separate sessions. Archive obsolete temporary
projections and serialize the checks if the disk cannot fit both.

If compilation grows before the first test, measure cache writes and resident
memory independently. Trace the root test imports through package names and
package-relative paths, including imports in nested files. Compare this set
with dependencies pulled in by Build declarations. In a temporary snapshot
keep the root tests, real implementations and provider grants unchanged.
Omit unrelated test registrations and probes only after checking all callers.
Check the compiler and bundled library match before starting a large run.

After rebasing, rebuild the temporary dependency list from the new imports.
Filtering the test group alone still loads packages declared in transitive
Build files. For SourceToNativeTests, check the source-to-psi manifest as
well as the application manifest. Preserve system provider selection and
compare the focused test body byte for byte with the rebased source. Report
the file count from the compiler and which registrations were omitted.

## Work one layer at a time

Start with a real project on both commands. Use the [focused baseline](integration.md#focused-baseline)
and the previous run's first failure. Check recent merges before implementing
anything. Trace the production calls separately from tests. For example,

```sh
git grep -nE '::(prepare_build_sources|parse_selected|run_project_build_driver|publish_checked_application|emit_default_application)\(' -- source/application source/subsystems/compiler ':!*_test.omg' | cut -c1-180
```

1. Pick the first layer blocking the project. Follow the data from the actual
   caller to the next consumer, including who keeps the bytes alive. Look
   ahead for the next unconditional refusal on both commands.
   Check [active claims by path](troubleshooting.md#concurrent-changes)
   before editing and again before a long build if the first failure changed.
   Include the producer, its immediate consumer and their shared tables.
2. Batch the entire layer across callers, shared code, dependencies and
   positive and negative tests. Reuse working packages. A new helper used
   only in tests leaves the project blocked. Keep the batch open until the
   command reaches the next real check or an external dependency blocks it.
3. Run the smallest check that can reject an uncertain assumption. Combine
   compatible checks. For installed Build failures, run the [Build input tests](troubleshooting.md#build-input-probe)
   before rebuilding the CLI. Then build the hosted compiler once for the edited
   inputs. Run both commands on the same project, its direct file and a
   broken twin. Run the emitted executable. Keep results for unchanged
   inputs and rerun affected checks after rebasing. Save the tested revision
   with the results. Before acting on a failure, check what merged in those
   paths while the build ran. Reuse the first failing input on the new code.
4. Compare how many projects reached the next layer and how many produced
   the expected result. If the same command stops in the same place, trace
   why the new path was skipped before doing another build. Continue with
   the next layer on the same project. A merged PR alone advances no case.

Serialize Rust tests and Clippy that share a target directory. Run independent
Omega checks alongside them when memory permits. For Omega-only changes,
reuse the compiler. Consult [troubleshooting](troubleshooting.md) only for
a scoped build or a relevant failure. Add new failure recipes there so the
main loop stays short.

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
   or [native](../../../source-rust/subsystems/compiler/psi-to-code/driver/driver.rs)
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
time timeout 120s "$RUST_OMEGA" run --tests --group driver::source_batch::tests::resolution::ResolvePipelineTests::run \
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
timeout 2h ./target/release/xtask sample-gate --compare-hosted --target linux_x86_64 \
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
