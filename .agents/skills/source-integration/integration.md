# Hosted compiler integration inventory

A direct file reaches a native executable. An authored Build stops before
the CLI has an admitted product entry. Keep these routes separate when
counting progress. Start with the shared entry selection problem.

For a direct-file failure, compare a constant with a mutable local that is
reassigned before a terminal dispatch. Check the new value by crashing on
the wrong branch, and keep an immutable-store twin. If checking succeeds
but both commands stop at publication, compare the application statement
filter with the lowered instructions and the existing Stage 07 mappings.
If indexing a second table through a resolved symbol fails proof, reduce
the nested lookup before rebuilding. Compare widening the index with
passing the symbol and table to a helper that checks the one-based ID
against the table length and indexes in the same branch. Keep invalid IDs
refused. See [the local store probe](https://github.com/CathedralOS/Omega/pull/17445).
Check new negative twins for direct dependency authority too. Reading
CheckRefusal.kind through a frontend result requires the checked-program
package in the test root even though the frontend already imports it.

For signed comparisons vary one property at a time. Compare equal positive
values at different widths, then compare a wrapped negative byte with a
wider signed zero. Reverse the ordering to require a trap. Repeat without
mutation to distinguish an operation refusal from a local store failure.
Count mixed signedness separately because it needs exact mathematical order.

For mixed comparisons, pair a negative signed word with an unsigned word
that has identical bits. Check equality, both directions of order and the
nonnegative case. Include an unsigned operand above the signed maximum.
Use actual runtime operands to exercise native comparison instructions.

When Linux Arm64 emulation is available, run the emitted executable with
`timeout 4 qemu-aarch64 <path> < /dev/null`. Report emulation separately
from hardware execution. Invert one branch to check that the program
actually traps. Compare trap outcomes by meaning since exit codes differ.

The generic checked Psi publication error can hide several independent
filters. Start with a mutable `126i8` and change just the assignment or
comparison. Check `+| 2i8` and `*| 2i8` against `127i8`, `& 3i8` against
`2i8`, `^ 1i8` and exact `+ 1i8` against `127i8`, then compare the
unchanged value with unsuffixed `126`. Check the Rust outcomes together.
Inspect `supported_integer_operation`, `supported_comparison` and the
lowered proof of exact bounds independently before changing publication.

Pair exact `126i8 + 1i8` with `127i8 + 1i8` using a mutable input, and
compare both with saturation and wrapping. A bounds flag alone does not
prove signed safety. Check that the producer uses the signed maximum
(127 for i8), handles the lower bound and invalidates stale bounds on
assignment. Keep exact signed publication closed until those checks pass.
For unsuffixed comparisons include a literal outside the carrier range.
The same value with a wider explicit suffix tests mixed order instead.

When exact subtraction crosses zero, follow the result through another
store, multiply and add. Stage 06 records `exact_arithmetic_proved` for
publication separately from `value_has_bounds`. A known negative word can
carry a proof without an unsigned interval. Check `0i8 - 64i8` multiplied
by two, then subtract one or multiply by negative one to require refusal.
Check zero multiplication, cancellation, and the i64 minimum independently.
Use the full checker test manifest before the two scoped application builds.

For wrapping shifts vary the left operand and count independently. Shift
a signed byte left across the sign bit, then shift a negative value right
with a wider count. Compare counts of -1, the width, and width plus one.
The count wraps modulo the left width. Check arithmetic sign extension
against unsigned zero fill. Pair a Boolean count with the valid integer
case and require an exact shift by the width to fail. Inspect the Psi
operand rule for shifts before assuming both operands need the same type.

## Saved application contracts

A selected main machine alone cannot authorize a saved application. If
`--emit-psi` reports no unique checked entry, inspect the program entry rows,
the selected target and the admitted calling policy together. Keep the
verifier strict. Run `test_checked_saved_application_targets`,
`test_checked_saved_application_inspection` and
`test_checked_saved_application_refusals` together to isolate the
consumer. Its checked source supplies the body. Installed source selection
supplies target names, digests, applications and service surfaces. Compare
each surface byte for byte with Rust Psi across all six targets. Exercise
zero arguments and unsigned returns on Windows and four arguments on macOS.
Check that missing policy fails before adding the test calling policy.
Derive each closed ABI key from its requirement and declaring receiver.
The root application owns the policy instance. Compare the ordered pair of
IDs with the calling instance in Rust Psi, including the shared storage
entry. Linux and Windows together have four references to three distinct
ABIs. A matching service surface alone does not prove the calling keys.
Check runtime parameter IDs separately from the declaring application.
They use the complete requirement and the source parameter name. Resolve
parameter and return type spans in the published name pool. A nonzero
length alone cannot detect an offset into the wrong surface.
Verify retention and saved emission, wrong fingerprints, truncated
bytes and absent targets. Report fixture-backed results separately until
the installed plan produces the policy. On an interrupted comparison, confirm
the compiler PID has exited before moving its stale .omega-occupant.
Use the exact test group with --timings. Restore all backend dependencies
when switching from a diagnostic to the saved emission test. If
the group is still too broad, keep the changed test body byte-identical
in a scoped copy, verify that with diff and report the smaller count.

## Scope and evidence

Manifest census at `5fe68380737`. Recount candidates with
`git grep -l -E '^machine build[(<]' -- 'source/**/build.omg' | wc -l`. The 1,347 roots comprise 13
application, 11 foundation, 6 library, 5 source, 94 package manager, 44
interpreter and 1,174 compiler roots (56 Build, 1 facade, 417 source to Psi,
358 Psi and 342 Psi to native). Check unmatched files with `git grep -L`. All candidates matched at this revision.

For current entry points, follow the [command map](../../../source/application/README.md)
or [compiler map](../../../source/subsystems/compiler/README.md). The results below
describe the recorded runs. Paths are relative to [source](../../../source/). C means
[subsystems/compiler](../../../source/subsystems/compiler/). The states
apply to the named route only. Tested means observed in the focused batch,
partial means a live caller with narrower behavior, disconnected means an
existing implementation lacks this caller, missing means the specified
handoff has no result here, and unknown needs investigation.

| Route or result | State | Producer, consumer and evidence |
| --- | --- | --- |
| Installed direct executable | Tested | [compile](../../../source/application/commands/compile/compile.omg) dispatches targets. [The project runner](../../../source/application/project_build/project_build.omg) passes the image to [the output directory writer](../../../source/application/project_build/build_directory.omg) for publication. Linux x86-64 ran. |
| Native image | Tested | [application_image](../../../source/application/project_build/source_to_native/application_image.omg) passes checked bytes to C/psi-to-code/driver/saved_psi_to_native and compares target, entry and fingerprint. Other backend routes remain unknown. |
| Interpreted direct file | Tested | [run](../../../source/application/commands/run/run.omg) sends the checked artifact to execute_compilation. Saved Psi uses execute_artifact separately. |
| Checked Psi | Partial | C/source-to-psi/source_to_psi_envelope.omg supplies check_parsed_text and publish_checked_application to the direct build route. The scalar sample exercises parsing, resolution, typing, preparation, lowering and checking. General multi-file support is unknown. |
| Default entry | Tested | [build_entry](../../../source/application/project_build/entry/build_entry.omg) counts free main declarations. C/build/manifest-planner selects default_main_slot for the named file. |
| Authored run | Partial | [Shared planning](https://github.com/CathedralOS/Omega/pull/16958) runs before application checking. Both commands reject malformed bindings. Successful parsing and resolution feed shared typing and typed machine selection. Valid plans still need Build execution. |
| Authored build | Partial | [Manifest planning](https://github.com/CathedralOS/Omega/pull/16989) retains target slot and implementation expression handles. The project runner emitted only default_main_slot in this run. Resolve the implementation from the frozen syntax during admitted execution. |
| Selected source files | Partial | [Both commands](https://github.com/CathedralOS/Omega/pull/17166) retain the original entry, append the installed declarations and modules, then parse the additional files once per plan. Only the declaration page shares the entry's scope. |
| Installed core files | Partial | [Larger syntax pages](https://github.com/CathedralOS/Omega/pull/17214) and [binder bounds](https://github.com/CathedralOS/Omega/pull/17243) let the [probe](troubleshooting.md#historical-two-case-probe) parse 25 files. [The CLI](https://github.com/CathedralOS/Omega/pull/17257) forwards 34 imports for scoped lookup. |
| Build name lookup | Partial | At `8134c03678c`, the two probe cases retained 637 and 638 symbols after [the capacity change](https://github.com/CathedralOS/Omega/pull/17277). Both reached a duplicate declaration at byte 19298 in memory/layout.omg. Use the [Build input tests](troubleshooting.md#build-input-probe) for the current workspace. |
| Activation and evaluation | Disconnected | C/build/project-build/driver/driver.omg exposes execute_project_build_pipeline. [The facade](https://github.com/CathedralOS/Omega/pull/17024) passes the planned Build name span to the [driver](https://github.com/CathedralOS/Omega/pull/17007). It requires one selected typed machine there and reports its symbol. [Planning](https://github.com/CathedralOS/Omega/pull/17041) requests the prelude. [Source selection](https://github.com/CathedralOS/Omega/pull/17077) requires admitted declarations and eight modules. [Source preparation](https://github.com/CathedralOS/Omega/pull/17094) appends and checks their installed bytes. The CLI still needs a checked invocation before it can evaluate the Build. |
| Root resolution | Partial | [Driver settlement](https://github.com/CathedralOS/Omega/pull/16981) consumes occurrence-specific candidate ranges and returns admitted slot and symbol pairs. The driver envelope passes empty requests. Supply rows from actual Build execution, preserving source selection and visibility. |
| Dependency closure | Partial | The planner normalizes locators. Trace [package entries and bindings](../../../source/subsystems/compiler/build/inputs/package/entries-and-bindings) and subsystems/package-manager/driver before joining selected sources to the product. |
| Providers | Disconnected | The project driver exposes admit_and_settle_providers. The hosted cases stop before reaching it. Provider behavior remains unknown. |
| Registered tests | Partial | The project runner refuses test modes. The driver's plan_project_build_and_tests still needs real groups and an execution consumer. |
| Full graph and self-hosting | Unknown | application/build.omg requires a full dependency build and then a hosted rebuild. Scoped runs cover neither. |

## Dependency order and acceptance

1. Carry authored root selection into both commands. Validate binding shape,
   admit and evaluate the Build, resolve the selected slot and exact machine
   against the product source and feed that checked identity to publication.
   Use [entry roots](../../../wiki/spec/build/entry_roots.md). Never infer a
   sibling main or turn an AST observation into admission evidence.
2. Join selected dependencies and product files. Exercise
   samples/spec/packages/dependency_alias_reuse/build.omg and its supplier.
   Compare with Rust before recording an expected result.
3. Settle bundled providers and their authority. Use process_exit_binding
   below. Then widen to multi-file library consumers.
4. Connect registered test groups to each engine. Compare refusals and
   declared outputs. Run the full sample gate from [the skill](SKILL.md)
   before claiming parity. Track remaining families by producing stage.
5. Reproduce full graph memory growth with bounded dependency subsets,
   comparing peak memory at fixed settings. Establish the cause before
   another full attempt. Build and exercise the hosted compiler on itself.

## Focused baseline

Linux x86-64 at `71248b6759e`, existing Rust debug binary and scoped hosted CLI from
[the standalone change](https://github.com/CathedralOS/Omega/pull/16895).
These measurements describe reused binaries, not parity at this snapshot.
For each input and engine run `timeout 45 "$cli" run --target linux_x86_64 "$input" </dev/null`
and `timeout 45 "$cli" build --target linux_x86_64 --build-dir "$fresh" "$input" </dev/null`.
Use a fresh directory per build. Run the reported file with a five second
timeout and closed stdin. Capture exit status, both streams and outputs.

| Input under samples | Rust run and native | Hosted run | Hosted build and native |
| --- | --- | --- | --- |
| programs/basics/standalone/main.omg | 0, empty | 0, empty | 0, native 0, empty |
| programs/basics/standalone/build.omg | 0, empty | 200, source check | 1 after planning, no image |
| spec/language/process_exit_binding/build.omg | 35, before plus newline | 200, source check | 1 after planning, no image |

These historical run diagnostics changed in [the shared planning batch](https://github.com/CathedralOS/Omega/pull/16958). At `1a8f629dd92` both authored runs exit 200 after planning with an explicit Build execution refusal. Direct execution still matches. The next shared gap is Build activation.

One of three inputs matched on both routes. Four native programs ran
(three Rust, one hosted). Two distinct stopping points. Six sample builds,
zero compiler rebuilds. No newly connected boundaries in this baseline.

Update changed rows when evidence changes. Keep one line per batch in the
PR with revision, host, binary paths, flags, scope, elapsed time, compiler
and sample build counts, newly passing boundaries per compiler build
(omit the ratio at zero), distinct failure families, matched inputs over
Rust passes, native executions, first remaining gap and next action.
Link the evidence here when changing a state. Keep raw logs out of the tree.

For hosted entries, compare the argument identity, access and storage
declaration at every ordinal. Two addresses can share a structural type
while retaining different identities. Check signed and unsigned results
separately and reject an unknown carrier without consuming a table slot.

When refreshing a scoped copy from Git, include rename destinations.
Use `git diff --no-renames --name-only --diff-filter=AM BASE HEAD -- source`
and compare copied files with the worktree before compiling. A plain AM
filter skipped the move from division_evidence.omg to integer_evidence.omg
and the application failed before scheduling any tests.

For a one-based local ID guarded by `id > start`, alpha.5 could prove
`(id - 1) - start` but lost the lower bound in `id - start - 1`. Convert
to the zero-based table index before subtracting the owner offset. Verify
that removing the guard still refuses and keep exact arithmetic.

For record parameters, check the field carriers as well as the record ID.
Rust emits separate address and u64 declarations for the linear Extent.
The image and initial storage parameters share the record and have distinct
identities. An inline carrier must match the field's wire kind and width.

When a cached rules check names a missing directory after a rebase,
compare the directory list in `tools/xtask/rules/bootstrap_subset.omg`
with the reported path. The constructor moved and was later retired,
leaving two different obsolete paths in older binaries. Run
`./target/release/xtask check-rules` from the updated worker to refresh the checker
before investigating source files or restoring retired paths.

## Avoid duplicate interpreter runs

Read the test plan before starting another process. On alpha.5,
`build --tests` schedules both Psi and native when available. Running
`run --tests` on the same cases concurrently duplicated interpreter work
on a four-core host. Prefer one `build --compare-tests` batch for the
changed groups. Registered tests use the fixed TEST_PSI_WORK_ALLOWANCE
(100 million units on alpha.5). Even `run --tests --psi-work-budget 400000000`
stopped at 100 million. Preserve completed results and measure an expensive
case separately through a temporary application entry that invokes its
original buffer wrapper and test body. Run `omega run --psi-work-budget
400000000` without `--tests`. A small countdown program exhausted one unit
and passed with the larger limit. Preserve both emissions from the same
retained artifact. Report separate engine observations as such. They do
not turn an incomplete registered comparison into a pass.

## Check focused builds after package moves

Create focused copies from the revision being tested. Reapply only the
test selection. After a directory rename, copying old manifests into the
new tree can leave hundreds of invalid dependencies even when the files
themselves landed in the right place. Before compiling, resolve each
literal Source::Path location relative to its declaring build.omg and
check that the destination exists. Restore affected manifests from the
tested revision as a batch, then repeat the path check. This only checks
paths. The compiler still checks package names and imports.

Also compare each focused manifest's dependency declarations against
the tested revision. A path check cannot see a missing declaration.
For example, a copied syntax resolver omitted the new service-reaches
dependency even though every remaining location existed. Keep all current
dependencies when narrowing registrations, including dependencies of
transitive packages. Remove any test-only tags along with their groups.

If that current graph exceeds host memory, narrow a disposable copy by
following the selected test imports through each package. Keep the exact
test bodies, their helpers and every dependency used by those imports.
Compare the remaining manifest edges with the resulting package list.
Include named DependencyRegistration values and discard only unused ones.
Two named dependencies (Psi and bignum) survived a filter that considered
only discarded registration results. A narrower entry point alone still
reached 14.9 GB. Preserve bundled services and grants, check the focused
copy with the compiler, and report the reduced scope. After a compiler
is killed, verify its recorded PID is gone before moving a stale
.omega-occupant out of the disposable build directory.

An explicit import list is only a starting point. Keep all declared
edges between selected packages, even if a file never names the package.
A field read can require direct authority for its defining package.
Removing pattern_bindings from statements_and_transitions prevented
transition_blocks.collect from reading BoundFieldDescriptor.binding.
Compare the selected manifests with the current originals when a
selection reports missing direct dependency authority. Restore the
existing authority in the copy before diagnosing the compiler.

## Check shared sizes and block offsets before an image build

Use the installed contract count for supplier tables. When the thirteenth
contract landed, three fixtures still allocated twelve slots. Check all
callers of seed_entry_contracts as a batch.

Check both dense block lookups (allocator and emitter) when a one-based
ID fails exact subtraction. Use a small input with the same branch shape
for each lookup, including the fallback arm after rejecting IDs at or
below the base. Run `omega source analyze FILE --summary` on the original,
the reordered subtraction, and a twin allowing equality. Alpha.5 rejected
the original and the unsafe twin for both lookups. Both reordered versions
passed. Preserve the strict guard and the sparse lookup path.

## Measure a large saved application case directly

Use [hosted.omg](assets/saved-applications/hosted.omg) for the six
policy identities and [images.omg](assets/saved-applications/images.omg)
for the two images from one artifact. Each calls the test through its
original workspace initializer. Work in a disposable copy at the tested
revision. Keep the test function and helpers byte-identical.

1. Copy the selected file as `hosted.omg` beside the copied
   `source/application/project_build/source_to_native/build.omg`.
2. In the copied manifest keep the current package name, dependencies
   and services. Change the product to `BuildProduct::Application`.
   Replace test imports with `use hosted.omg as checks;` and group
   registrations with
   `Build::bind(builder, linux_x86_64::ProgramEntry, |checks|::main);`.
3. From that directory run
   `omega build --no-opt --target linux_x86_64 build.omg` and
   `timeout 120 build/omega-program < /dev/null`. Independently run
   `timeout 4500 omega run --psi-work-budget 400000000 --target linux_x86_64 build.omg < /dev/null`.
   Run one command at a time per build directory. Record process status,
   test scope, and any fixed-allowance failures from the registered group.
