# Hosted Omega CLI

Start at [main.omg](main.omg). The bound program entry calls
[application.omg](application.omg), which reads a single invocation and
dispatches it. The corresponding Rust entry is
[main.rs](../../source-rust/application/src/main.rs).

[build.omg](build.omg) loads [product.omg](product.omg). The product binds
`entry_start` and selects the host target. Follow the imports in the command
handler to see what runs.

## Follow a command

[arguments/arguments.omg](arguments/arguments.omg) picks a parser. Each
parser advances the same [cursor](arguments/cursor.omg) and returns an
[Invocation](arguments/invocation.omg). The caller owns the argument and
build-input buffers. [application.omg](application.omg) matches the result
and selects a handler or prints [usage](arguments/usage.omg).

For `source analyze`, `source complexity`, `source rewrite` and source-mode
`psi inspect`, [target resolution](arguments/target.omg) maps one `--target`
to a profile. An omitted target uses the [host](project_build/inputs/host_target.omg).
Analysis uses that profile for both source and saved Psi inputs.

| Command | Read the request | Handle it | Next decision |
| --- | --- | --- | --- |
| `build --list-profiles` | [compile](arguments/commands/compile.omg) | [list_profiles](commands/compile/compile.omg) | [List parsed names](commands/compile/profiles.omg) using [free declarations](project_build/entry/profiles.omg) |
| `build` and bare inputs | [compile](arguments/commands/compile.omg) | [run_build](commands/compile/compile.omg) | [Prepare the project](project_build/project_build.omg) or [load saved Psi](commands/compile/saved_psi.omg) |
| `run` | [run](arguments/commands/run.omg) | [Source or artifact](commands/run/run.omg) | [Execution limits](execution/policy.omg) and the [interpreter](../subsystems/interpreter/engine.omg) |
| `psi inspect` | [inspect](arguments/commands/inspect.omg) | [Source or artifact](commands/inspect/inspect.omg) | [Read or compile the artifact](saved_program/input.omg) and [report errors](commands/inspect/inspection_error.omg) |
| `chi` | [chi](arguments/commands/chi.omg) | [chi](commands/chi/chi.omg) | [Admit or compile `CHI0`](../subsystems/compiler/chi-to-psi/chi_to_psi_envelope.omg) and [emit native image](../subsystems/compiler/facade/publication/native_image.omg) |
| `source parse` | [source](arguments/commands/source.omg) | [parse](commands/parse.omg) | [Inspect one file](parsed_file.omg) |
| `source format` | [source](arguments/commands/source.omg) → [format options](arguments/options/format.omg) | [format](commands/format.omg) | [Read source bytes](read_file.omg) |
| `source analyze` | [analyze](arguments/commands/analyze.omg) | [Source or artifact](commands/analyze/analyze.omg) | [Render findings](commands/analyze/render.omg) |
| `source complexity` | [complexity](arguments/commands/complexity.omg) | [run](commands/complexity/complexity.omg) | [Analyze the checked workspace](commands/complexity/complexity.omg) |
| `source rewrite` | [Parse options](arguments/commands/rewrite.omg) and [select rules](arguments/options/rewrite.omg) | [run](commands/rewrite/rewrite.omg) | [Plan edits](../subsystems/source/rewrite/plan.omg) and recheck the staged source |
| `packages` | [packages](arguments/commands/packages.omg) | [packages](commands/packages/packages.omg) | [Package manager](../subsystems/package-manager/README.md) |

The Rust [dispatcher](../../source-rust/application/src/main.rs) also routes
[parse](../../source-rust/application/src/commands/parse.rs) and
[format](../../source-rust/application/src/commands/format.rs) on the main thread.

`psi inspect` and `source complexity` use the same [machine selection](../subsystems/compiler/facade/publication/inspection.omg).
It takes the resolved symbols, lowered program and requested path. A match
identifies one declaration and its first executable specialization. Two
different declarations with that path are ambiguous. For complexity,
`pack_display_names` stores each complete path in a shared byte buffer.
If the names or their row spans cannot fit, analysis stops before
[helper selection](../subsystems/source/complexity/helper_selection.omg).

For a reviewed host lock, [target selection](saved_program/host_packages.omg)
first checks the pin and selects a target from the recovered lock.
[Installation](saved_program/host_packages/installation.omg) allocates the
buffers for [provider projection](saved_program/host_packages/providers.omg).
Projection checks the source subject and native receipts before handing
the retained frames and binding rows to the interpreter.

For source inputs, `psi inspect`, `source analyze` and `source complexity`
check the [published length](inspection/inspection.omg) before using a Psi
artifact. In [complexity](commands/complexity/complexity.omg),
`publish_for_analysis` returns the selected machine and fingerprint only
on success. Both sides must succeed before the command prints a comparison.

The [Rust application](../../source-rust/application/README.md) follows the
same division of work. Shared token rules, validation and compile options
have [one test plan](arguments/options/build.omg). Exit policy belongs to
[commands](commands/policy/policy.omg). [Inspection](inspection/build.omg)
and [execution](execution/build.omg) each test their policies separately.

## Follow a test selector

For `run --tests`, `build --tests` and `build --compare-tests`, the
[argument cursor](arguments/cursor.omg) saves each distinct group or tag
in the [request](arguments/options/test_selection.omg) before reusing the
argument buffer. The request travels with the command's source inventory.

After the Build returns for a target, [plan](project_build/testing/test_selection.omg)
joins that request with the [registered names and tags](project_build/entry/activation/group_catalog.omg).
[Selection](../subsystems/compiler/foundation/test-selection/selection.omg)
validates every operand before writing one decision per registration.
For a named local Build, [project preparation](project_build/project_build.omg)
uses the canonical root and returned project name to
[identify the issuing file](project_build/entry/host/queries/local_query_pages.omg).
Its selected local Product inherits that identity before resolution. The
original Build page stays unchanged.

When a Package imports dependencies, the [Build host](project_build/entry/host/dependencies/package_closure.omg)
checks the child graph against the issuing Package. The [returned groups](project_build/entry/activation/returned_groups.omg)
keep the parent activation, checked root, dependency count and final child
activation together. Only the parent contributes tests to this run.

[Group imports](project_build/entry/product/group_imports.omg) assign a file
slot to each returned registration in execution order. The first distinct
file is the Product entry. Each further local file gets one slot even if
several registrations use it. [Product pages](project_build/test_groups/admission/product_pages.omg)
reads the syntax, bindings and checked facts for an additional file without
replacing the entry page.

[The scheduler](project_build/testing/test_schedule.omg) receives that Product, the
typed pages and the selected registrations. It calls
[admission and discovery](project_build/test_groups/planning/entries.omg), then
[preflight](project_build/test_groups/planning/preflight.omg) freezes one
[roster](project_build/test_groups/planning/roster.omg) in registration and source
order. Each registration stores the end of its range and the engines to run.
A refusal clears the plan. Empty groups keep a zero-length range.

[Plan reporting](project_build/testing/test_notes.omg) writes the scheduled engines
before either runner allocates streams. At this point the hosted runner
has no retained runtime binding receipt. It publishes each artifact just
before execution.

Follow `execute` in [psi_tests.omg](project_build/testing/psi_tests.omg) for
`run --tests` or [build_tests.omg](project_build/testing/build_tests.omg) for
`build --tests` and `build --compare-tests`. Each runner owns its capture
buffers, asks the roster for the next test and records the verdict.
An unavailable engine leaves its test in the roster. When no engine can
run, the runner records an incomplete result without publishing an artifact
and continues to the next test. A failed test blocks build publication.
The [report](project_build/test_groups/reporting/results.omg) retains one row per test,
including its group ordinal, symbol and engine verdict.
[Result reporting](project_build/testing/test_report.omg) checks the runner's totals,
resolves names and writes each row before the command reuses the checked
Product workspace. Discovery failures go directly to the same reporter
before either runner starts.
[Registered sources](project_build/test_groups/admission/registered_sources.omg) uses
each test symbol to recover its checked file for publication. Two files may
declare the same machine name. The selected requirement and test symbol
must still match on that file.

For `build --tests`, [engine planning](project_build/test_groups/planning/engine_plan.omg)
translates Build policies to the scheduler and chooses engines for the target.
[Native admission](project_build/test_groups/admission/native_admission.omg) checks a direct
entry without invoking Psi. The [native launcher](project_build/native/native_test.omg)
emits, runs and removes one executable. [Result assessment](project_build/test_groups/reporting/engine_results.omg)
requires every started engine to pass its own expectations. With
`--compare-tests` both observations must also agree. Private filesystems and
fixture adapters remain unsupported here.

## Follow a rewrite request

The [parser](arguments/commands/rewrite.omg) treats the last positional as the
source root, even if it spells a rule. Each following positional confirms the
previous one as a rule. [Positionals](arguments/options/rewrite.omg) keeps the
first invalid rule or the selected rule mask and the current root. The
[rule registry](../subsystems/source/rewrite/rules.omg) owns exact names,
selection bits and report labels. The command validates the mask and passes
it directly to analysis. After option scanning, the parser returns a [RewriteRequest](arguments/invocation.omg)
or a usage error. The [dispatcher](application.omg) passes the request directly
to [run](commands/rewrite/rewrite.omg), which also owns the rewrite usage text.

Follow `execute_rewrite_in_workspace` to see target and input selection.
`plan_rewrite` calls `plan_growing`, which passes the checked program and source
to [analysis](../subsystems/compiler/facade/rewrite.omg). For a clause edit, the
name span must match a private root machine with an ordinary body and no
conformance contract. The planner scans once, computes machine effects
and plans deletions against those same tokens.
The command rechecks only a complete plan. With `--check`, it reports the
edits and leaves files alone.
For a write, [commit_file_edit](commands/rewrite/commit.omg) checks for a
pending recovery journal. [Staging](staged_file.omg) writes a
new sibling with the original permissions, syncs it and closes it. The
commit step compares the current regular file to the planned bytes through
EOF before renaming the sibling over the original.
See the [rewrite contract](../../wiki/spec/build/command_line.md#source-rewriting)
and the [Rust parser](../../source-rust/application/src/arguments/source.rs).

## Where the hosted commands stop

The dispatcher can recognize a request before the hosted compiler can
execute it. To follow a refusal, start at the last decision below.

| Request | Hosted behavior | Rust counterpart |
| --- | --- | --- |
| `source rewrite` | [The hosted writer](commands/rewrite/commit.omg) handles one root. Verification and rename are separate operations. Durable rollback across multiple files is still missing. | [Rewrite](../../source-rust/application/src/commands/rewrite.rs) |
| `chi compile-provider` | [The hosted Chi adapter](commands/chi/chi.omg) runs full `CHI0` admission, Stage 06 checking, and Stage 07 `PSIART` publication, then fails closed until shared-library + `OMGCMPD` emission is wired into `source/application`. | [Chi](../../source-rust/application/src/commands/chi/chi.rs) |
| `packages install` and `packages update` | [The package handler](commands/packages/packages.omg) starts or resumes a [transaction](commands/packages/recovery.omg). The [driver](../subsystems/package-manager/driver/transactions/transaction_driver.omg) verifies the generated root-role review before publication. The full Rust change set still needs to be wired in. | [Package commands](../../source-rust/application/src/commands/packages/packages.rs) |

## Source and saved inputs

For a standalone file, [project preparation](project_build/project_build.omg)
parses the file once and plans a separate entry for each target. A free
`build` takes precedence over `main`. With [core's default Build](../../wiki/spec/build/command_line.md#build-first-entry-selection),
a free `main` takes no parameters and returns unit.
For an authored Build, follow [entry selection](project_build/entry/README.md)
to the interpreter, host requests and the returned Product.
[Source publication](project_build/source_to_native/application_image.omg)
checks the selected slot. The [installed publication facade](../subsystems/compiler/facade/publication/installed_publication.omg)
registers native imports from the published names and parameter kinds.
Both default and Build-selected entries go through `finish_staged_application`.
It publishes the installed policy with the program. Saving retains that
exact byte prefix and its manifest. For image output, `decode_and_emit_with_grow`
uses the checked producer identity or verifies the host-authorized
digest on load. Both paths decode into the same `ScalarProgram` and pass
its rows to [`compile_program`](../subsystems/compiler/facade/publication/native_image.omg).
The same checked Psi can
supply the [Alpha tape backend](../subsystems/compiler/psi-to-code/targets/isa-alpha/README.md)
for supported scalar programs.

The root Build selects optimizations through `builder.optimizations`.
[Manifest planning](../subsystems/compiler/build/manifest-planner/manifest_planner.omg)
decodes those choices for each target. Native emission consumes the evaluated
settings. Standalone source starts with the catalog defaults.

For an authored Build, the [site collector](project_build/entry/host/bindings/binding_sites.omg)
orders each pair of root calls with the dependency calls. The
[request loop](project_build/entry/host/dependencies/dependency_requests.omg) shares the
interpreter serial across both kinds of request. The
[binding handler](project_build/entry/host/bindings/binding_requests.omg) checks the
original receiver and the ticket. An unfinished binding at return cancels
the pending registrations. The launcher supplies the checked sites and retains the
executed paths before Product publication.

For a local Application, [Product preparation](project_build/planning/bound_product.omg)
resolves the executed alias against the original Build imports.
[Source capture](project_build/inputs/build_sources.omg) looks up the entry and
each imported helper in the Build and successor captures before reading
new paths. A supplied Application uses only the frozen package for authored
files. The [Product checker](project_build/project_build.omg) checks the same
source batch as a direct file. Each target selects its own entry from
the checked program.
A check failure uses the captured Product file and its own symbols to
report the failing operation. An explicit `terminates?` stays open in
the published contract, even when the body has a private progress proof.
[Entry selection](project_build/entry/product/local_product.omg) rejoins each
executed request to the original Build expression. The manifest planner
selects one binding for the requested target. Product admission must
resolve that same row to a visible machine. A Linux binding to `start` must
publish that checked body even if the file also declares `main`. Both
`build` and `run` check the published machine ID before using the artifact.

A local application can use a nullary hosted entry. On Linux, a Build
can also select a `CliEntry` that takes one shared list of byte views and
returns unit. For example, `omega run build.omg -- "a b" ""` passes two
arguments. The program name is excluded. In `--build-args debug -- x`,
the Build sees `debug` and the application sees only `x`. The parser saves
the range of process arguments so that empty arguments and literal flags
survive Build evaluation.

Source runs publish the checked machine selected by the binding. The
interpreter verifies the machine, signature and fingerprint before it lends
the guest its arguments. The list can contain up to 256 entries and its
bytes share the 512 KiB interpreter arena. Reading a byte requires a
checked bound on both the selected argument and the byte within it.

This path uses a single local file and the default proof settings. It
requires a named Application and no pending dependencies or tests. When
a closed successor returns that Application, the binding must come from
its own reserved Build file. The command checks both the captured path
and source bytes before planning the entry.

Emitting a Linux CLI executable or a saved CLI entry still requires
a process entry contract in the output artifact.

[Source parsing](commands/parse.omg) and [profile listing](commands/compile/profiles.omg)
share [one file reader and syntax page](parsed_file.omg). It reads through EOF, validates UTF-8
and calls the [single-file parser](../subsystems/compiler/source-to-chi/source-syntax/source_syntax.omg).
For malformed input, follow [source diagnostics](project_build/diagnostics/source_diagnostics.omg)
for project builds or [single-file diagnostics](parsed_file.omg). Profile listing stops at the parsed
root declarations. It never resolves imports or runs the Build.

[Format options](arguments/options/format.omg) select either standard input
or paths before the [formatter](commands/format.omg) starts. Both routes use
[the same reader storage](read_file.omg) and syntax checks. The formatter reuses
one parser workspace across files and parses changed text before reporting or
writing it. Format and rewrite [stage a synced sibling](staged_file.omg) before
renaming it into place. Directory formatting includes source directories named
`build` and `target`. With `--stdin`, it writes the result to standard output. With
`--check`, it reports changes on standard error and leaves the input untouched.

Saved compilation and inspection use [snapshot](saved_program/input.omg).
They read at most 64 KiB at a time and retain one contiguous page allocation
for random access. The host byte limit applies even when the file grows or
reports no size. All targets and output retries share the same bytes.

The [identity index](saved_program/identities.omg) uses separate pages
sized from the semantic prefix. The decoder checks that the count fits
the section before allocating, then validates every string and rejects
duplicate names. The ordered names, proof keys and catalog scratch have
disjoint spans. Each scalar body resolves its signature against the ordered
names. Publication replay, proof matching and machine tables still have
their own limits.

The [canonical native driver](../subsystems/compiler/psi-to-code/driver/canonical_native_pipeline/canonical_native_pipeline.omg)
compacts scalar value IDs per machine before admission. Hosted selection
through emission runs in batches of up to 16 functions. Calls are patched
after the final batch. The scalar decoder and admission still require the
whole program to fit their tables.

Run and analysis still use bounded buffers via [read_artifact](saved_program/input.omg).
Inspection can report on programs the interpreter cannot run. Execution requires the
manifest identity from a trusted producer. That identity check leaves the
interpreter's checks on synchronization, host calls and supported operations
in force. See [the run adapter](commands/run/run.omg) for the exact refusals.

## Linux x86-64 smoke checks

Run these from the repository root with the Rust compiler on PATH.
The artifact commands assume an existing file and its producer-supplied manifest ID.

```sh
omega build --target linux_x86_64 --build-dir /tmp/omega-app source/application/build.omg
/tmp/omega-app/omega-program --version
/tmp/omega-app/omega-program source parse samples/programs/basics/standalone/main.omg
/tmp/omega-app/omega-program source format --check source/application/main.omg
/tmp/omega-app/omega-program source analyze --help
/tmp/omega-app/omega-program source analyze --artifact "$artifact"
/tmp/omega-app/omega-program psi inspect --help
/tmp/omega-app/omega-program psi inspect --artifact "$artifact"
/tmp/omega-app/omega-program psi inspect --artifact "$artifact" --emit-observation-profile /tmp/out.obs
/tmp/omega-app/omega-program psi inspect --artifact "$artifact" --verify-observation-profile /tmp/out.obs
/tmp/omega-app/omega-program run --help
/tmp/omega-app/omega-program run samples/programs/basics/standalone/main.omg
/tmp/omega-app/omega-program build --build-dir /tmp/omega-standalone samples/programs/basics/standalone/main.omg
/tmp/omega-standalone/omega-program
/tmp/omega-app/omega-program run --trusted-artifact "$manifest" "$artifact"
for package in arguments/options commands/policy inspection execution project_build/entry project_build/source_to_native
do
    omega build --compare-tests --target linux_x86_64 "source/application/$package/build.omg"
done
```

The [bootstrap compiler](../../bootstrap/omega/README.md) must build this
same application. The hosted CLI can compile standalone scalar programs to
[Alpha tape](../subsystems/compiler/psi-to-code/targets/isa-alpha/README.md) using the shared
frontend, Psi publication and register lowering stages.

```sh
/tmp/omega-app/omega-program build --target alpha_bootstrap --build-dir /tmp/omega-alpha example.omg
omega build --build-dir build/alpha-ref tests/bootstrap/interpreted/alpha/reference/build.omg && ./build/alpha-ref/omega-program /tmp/omega-alpha/omega-program.tape
```
