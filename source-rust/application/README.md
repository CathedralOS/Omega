# Application

This directory (`application/`) is the Cargo package `omega`, providing both
the `omega` CLI binary and the `omega::build` library entry for ordinary
project builds. The CLI parses a command, hands it to that command's one owner,
and turns the result into output and an exit status:

| Command | Owner |
| --- | --- |
| `omega build <root.omg>`, `--check`, `omega psi inspect` | the compiler |
| `omega run` | the interpreter runtime |
| `omega source parse` / `format` | the [source subsystem](../subsystems/source/source.rs) |
| `omega packages install`, `omega packages update`, `omega packages audit` | the package manager |

[main.rs](src/main.rs) dispatches an invocation. [Arguments](src/arguments/arguments.rs) owns command spelling. [Commands](src/commands/mod.rs) presents results and sets the shell exit status.

The [Omega command map](../../source/application/README.md#follow-a-command)
pairs each parser with its handler. Here the [compile adapter](src/commands/compile/compile.rs)
calls the [project runner](src/project_build/project_build.rs), exported as
`omega::build` by [lib.rs](src/lib.rs). [Inspection](src/commands/inspect/inspect.rs)
shares the [saved program reader](src/saved_program/input.rs) with execution.

For `psi inspect` and `source complexity`, [inspect_source](src/inspection/inspection.rs)
opens the product and passes the requested machine to the compiler. The
[hosted selector](../../source/application/inspection/machine_selection.omg)
uses the resolved symbols and lowered program for the same two commands.
Only a successful inspection supplies an artifact to
[complexity](src/commands/complexity/complexity.rs). In comparison mode the
command inspects the baseline first and prints nothing to stdout if either
inspection fails. The [hosted command](../../source/application/commands/complexity/complexity.omg)
uses `publish_for_analysis` for the same decision. The [measurement reader](src/commands/complexity/measurements.rs)
limits external TSVs to 4 MiB and hashes each supplied regular binary
in chunks up to a total of 512 MiB per file.

For source inputs, the CLI asks the package manager to prepare the project and resolve the dependencies its Build requests. Project planning opens the Product and hands its compiler request to the source pipeline. The saved-Psi reader decodes and authorizes an existing artifact for the native or interpreter entry. [Project preparation](../subsystems/package-manager/project/project.rs) · [Build planning](../subsystems/compiler/build/project_build.rs) · [Saved Psi](src/saved_program/saved_program.rs)

| Operation | Request and result |
| --- | --- |
| [Project build library](src/project_build/project_build.rs) | `omega::build::build_project` and `execute_project_build`: shared project preparation, admission, checking, and staged publication for the CLI and Rust release callers |
| [Compile](src/commands/compile/compile.rs) | CLI adapter over `omega::build` for ordered reports, timings, and saved-Psi publication |
| [Run](src/execution/execution.rs) | Run options to interpreted Psi termination and output |
| [Inspect](src/inspection/inspection.rs) | Source and machine, or a saved artifact, to a Psi inspection report |
| [Package operations](src/commands/packages/packages.rs) | Package selection and policy decisions to package-manager operations |

A grant in the root's `build.omg` accepts that claim or provider plan; a
dependency's claims are accepted through `omega.lock`. There is no second
admissions file.

`omega run app.omg` lowers the admitted source program to Psi and interprets it.
`--target` selects the target environment for interpretation. A run uses a
fresh temporary directory and streams guest stdout/stderr directly. To retain a
Psi artifact for inspection, use `omega build --emit-psi <file> app.omg`. To produce
a native executable, compile with `omega build app.omg` and launch the published
image on a matching host.

`omega build --compare-tests build.omg` executes each enabled, registered test
on both engines. The installed adapter supplies arguments and may check
returned fields in ordinary Omega. Each invocation receives its own configured
stdin and private filesystem. Build checks termination, stdout, stderr and
declared file outcomes. Matching traps or matching incorrect output fail the
test. A project with no selected tests reports zero comparisons.
[Build test comparison](../../wiki/spec/build/testing.md#comparing-native-and-psi-tests)

Find CLI integration tests under the behavior they exercise in [tests/](tests/).
[Source commands](tests/commands/README.md) cover parsing, rewriting, complexity
and analysis. [Compiler checks](tests/commands/checks/main.rs) cover diagnostics,
target selection and workspace validation. [Registered tests](tests/build/testing/) cover Build’s test groups
and provider selection, and [Psi tests](tests/commands/psi/) cover opening, inspecting
and running saved programs. Run a suite with `mbx test -p omega --test build_testing`
or a standalone target with `mbx test -p omega --test named_psi_inspection`.
The [manifest](Cargo.toml) maps each test target to its source file. Grouped
suites use a `main.rs` that lists their test modules.

For repository samples with application entry points, run
`./target/release/xtask sample-gate --filter samples/programs/basics/cli_mvp`. To run an
individual interpreted program, use `omega run app.omg`, which streams guest stdout
and stderr directly and exits with the guest status (203 on Psi crash, 202 on
incomplete budget, 200 on runtime/compilation failure).

Each registered test receives 4 MiB for stdout, 4 MiB for stderr and 8 MiB
in total per engine. Native runs have 60 seconds for execution and cleanup.
When a test exhausts its work, time or output allowance, Build reports the
invocation incomplete and runs the remaining selected tests.

A registered test that calls `ProcessExit::exit_process` fails its requirement
to return. On Unix the native wait status exposes only the low eight bits. A
different visible byte proves disagreement. A matching byte leaves the exact
exit comparison unavailable. A zero status can also come from a normal return
when the test has both paths.

`run --psi-work-budget <positive-u64>` supplies the full budget
to each invocation (default 10,000,000 logical work units). Exhaustion exits
202.

For a single invocation, `omega run` reads guest input from stdin and forwards
guest stdout and stderr directly.

Psi executes the selected program through the shared [hosted Terminal
runtime](../subsystems/interpreter/host/README.md). The runtime gives the
program an isolated hosted root and buffered output. The standalone CLI
hands ProcessExit to that fresh private domain; an embedding request hands
over no exit by default. The core ties each handover to the actual instance
and exact requirement.

Time: exact Darwin clock imports and Linux clock and wait syscalls share one
modeled clock private to the invocation, started from a snapshot of host time;
checked library calibration and retry code still run. Timespec writes and
read-only wait requests use the original authenticated loans and their retained
native placement. This signal-free model is no evidence of native latency or
interruption correctness.

Streams: exact MSVCRT and Darwin descriptor imports and Linux read/write
syscalls share the finite input and separate private stdout and stderr.
Captured loans use retained native placement; Darwin also accepts the admitted
pointer-and-length byte-view ABI. Retained and discarded counts go through the
same transfer. An explicit count stays inside the original borrowed extent; a
pointer to one array element does not grant the rest of its allocation. An
unknown kernel descriptor or a replay failure cannot produce an invented kernel
status. A large transfer is limited to the selected kernel page size, not an
impossible full-count write.

Descriptor-backed or unbounded waits, CPU clocks and other missing imports
can prevent execution. The Psi run reports the unavailable capability or
incomplete result.

The library is synchronous and has the compiler's stack requirements. The CLI
sets up its compiler worker stack; embedding callers must provide the same
stack size. This is not a scheduler, command bus
or new pipeline protocol. [The compiler](../subsystems/compiler/compiler.rs)
still passes representations through ordinary functions.

## Allocator defaults

On macOS the Rust CLI keeps mimalloc's timed purge (`MIMALLOC_PURGE_DELAY=1000`
and `MIMALLOC_PURGE_DECOMMITS=1`) to reduce swapping on memory-constrained
Macs. On Linux and Windows the CLI defaults to `MIMALLOC_PURGE_DELAY=-1` and
`MIMALLOC_PURGE_DECOMMITS=0`. Keeping freed pages available for later compiler
stages reduces page faults but can keep more memory resident until exit.

On Linux the CLI also defaults `MIMALLOC_ALLOW_LARGE_OS_PAGES` to `1`.
mimalloc falls back to ordinary mappings if large pages are unavailable.
Windows and macOS keep mimalloc's page-size defaults. On Windows this avoids
requesting the lock-pages privilege. Explicit environment settings override
these defaults on every platform.

## Page faults during repeated native builds

A long-lived Linux x86-64 host can reuse committed memory across builds.
The CLI binary's [opt-in measurement](src/commands/compile/compile_pages.rs) runs
the production build command with one persistent compiler worker and
mimalloc. It builds standalone, text greeting, prime sieve and bubble sort
from source into new directories. Every build must lower machines, verify
proofs and publish the same ELF bytes as its first build.

On a dedicated Linux VM under the repository heavy-job lock, run from the
worker root with a new output path. The test starts a dedicated process
with mimalloc settings for repeated compilation. Explicit settings override
the test worker's defaults below.

| Worker setting | Default |
| --- | --- |
| `MIMALLOC_PURGE_DELAY` | `-1` |
| `MIMALLOC_ARENA_RESERVE` | `64MiB` |
| `MIMALLOC_PAGE_FULL_RETAIN` | `0` |
| `MIMALLOC_PAGE_MAX_CANDIDATES` | `16` |

```bash
OMEGA_LIBRARY_ROOT="$PWD/source/library" \
OMEGA_PAGE_TEST_DIR="$(mktemp -d)/outputs" \
timeout 900 mbx test --release -p omega --bin omega --features compile-page-faults \
  -- complete_compilation_pages --nocapture --test-threads=1 </dev/null
```

The first seven passes warm the worker. The next three passes must record
zero minor and major page faults across all twelve builds. The interval
includes source acquisition, Build execution, checking, native generation,
publication, pending writes and the gaps between builds. Linux counters
include all process threads and waited-for children. Running other tests in
the same process can affect the count. The test compares the emitted files
after measurement and leaves them in the output directory for inspection.

The worker reports peak resident memory in KiB through the final build,
including startup and warmup. Retaining pages can keep temporary memory
from cache construction resident. To compare cold and warm caches, run
twice with the same initially empty private `OMEGA_CACHE_DIR` and a fresh
output directory each time. Compare fault counts and peak memory separately.
Fresh processes, other inputs, parallelism and memory pressure can change
the result.

## Command surface

The [command-line contract](../../wiki/spec/build/command_line.md) owns
ratified subsystem routing and public **Psi** naming; the spellings below follow
it.
The CLI passes the named path to the source subsystem. Its parse action checks the file with the compiler’s lexer and parser. Imported files may be absent.
`omega source complexity <root.omg>` [reports logical work](../subsystems/source/complexity/README.md)
for the published entry. Select another entry with `--machine` or inspect an already published dependency with `--helper`. Use `--budget` for a work threshold,
`--compare <baseline.omg>` to compare two source roots with version-2 identity headers, and `--measurements <file.tsv>` (optionally paired with `--baseline-binary <file> --candidate-binary <file>` for BLAKE3 verification) to screen external benchmark rows. This advisory command has no effect on
compiler decisions.

Enable `Optimizations::emit_report(@mutable builder.optimizations)` in `build.omg`
with `omega build --target macos_arm64 build.omg` to check the
native stores behind a logical work estimate. The [measurement guide](../subsystems/source/complexity/README.md#native-memory-and-measured-cases)
explains how to read the width buckets, separate stack demand from repeated
writes and compare individual benchmark cases.

For `omega source rewrite`, the [argument parser](src/arguments/source.rs)
keeps the last positional as the source root. Each preceding positional
selects one [registered rule](../subsystems/source/rewrite/rules.rs) in the
compiler query. The [command](src/commands/rewrite.rs) passes this query to
[rewrite analysis](../subsystems/compiler/source-to-psi/driver/rewrite_analysis.rs),
rechecks staged edits and reports them with `--check` or commits them.
See the [rewrite contract](../../wiki/spec/build/command_line.md#source-rewriting)
and [hosted command route](../../source/application/README.md#follow-a-rewrite-request).

Kept file names such as
`program.oterm` are internal artifact names and do not change.

The CLI package is **`omega`** (binary `omega`); there is no `omega-cli`.

The standalone interpreter uses the admitted runtime for the selected target
and providers. A missing adapter refuses execution.

**Implementation status.** The [standalone contract](../../wiki/spec/build/embedding.md#standalone-interpretation)
specifies bare `omega run app.psi` and confines source, contained saved Psi and
`--trusted-artifact` runs to the caller’s working directory read/write at `/` by
default; explicit `--run-directories-readonly` and `--run-directories-readwrite`
flags replace that mount. Standalone `omega run` never falls back to the raw
host filesystem or launches an unconfinable native provider: any required
binding that cannot honor the granted directories is refused before guest
effects. Without `--trusted-artifact`, saved Psi also runs under containment
ceilings (work, live-wait and output limits). Matching Linux and Windows hosts
supply confined mapped-directory filesystem adapters; targets without one (such
as macOS or cross-target filesystem runs) are refused before guest effects.

```bash
mbx run -p omega -- packages update --project samples/programs/basics/cli_mvp --target macos_arm64
mbx run -p omega -- --check samples/programs/basics/cli_mvp/main.omg
```

A hosted sample gets its target entry contract from std, an ordinary
dependency, so its first check or run needs the accepted program-entry
binding that `omega packages update` reviews (accept the pending decisions, then
rerun with `--resume`). Without it, the entry is rejected with a message naming
that review.

A hosted `ProgramEntry` takes zero arguments. A program can create a record in its entry machine and lend a placed view to a helper. The placed register example checks the write against the original record after the loan ends. [Entry contract](../../wiki/spec/build/entry_roots.md#entry-shape-and-arrival-bridge) · [Placed register example](../../samples/spec/build/placed_entry_ram/README.md)

Startup and dispatch live in `src/main.rs`; typed invocations are parsed in
`src/arguments/` and run in `src/commands/`. Full surface:

```text
omega --check [<root.omg>]
omega build [--offline] [--timings] [--timings-tsv]
      [--report-file <path>]
      [--build-input <path>]... [--optional-build-input <path>]...
      [--build-dir <dir>] [--target <name>]... [--disable-optimization <ExactName>]... <root.omg>
omega build [--compare-tests] <root.omg>
omega run [--psi-work-budget <positive-u64>] [--keep] [--target <name>] [--inputs <dir> | --input <file>...] [--outputs <dir>] <root.omg|program.psi>
omega psi inspect --machine <qualified> [--target <name>] <root.omg>
omega psi inspect --artifact <file> [--max-psi-input-bytes <bytes>] [--emit-observation-profile <new-file> | --verify-observation-profile <file>]
omega source parse [--] <file>
omega source format [--check] [--] <path>...
omega source complexity [--compare <baseline.omg> [--measurements <file.tsv> [--baseline-binary <file> --candidate-binary <file>]]] [--helper <qualified>] [--machine <qualified>] [--target <name>] [--budget <units>] [--analysis-limit <steps>] <root.omg>
omega source rewrite <ExactRule>... [--target <name>] [--check] <root.omg>
omega packages audit --kind <local|git> <locator> [--rev <rev>]
omega packages audit [--project <dir>] [--target <name>]... [--details] [--offline] [--build-input <path>]... [--optional-build-input <path>]...
omega packages install <source> [--rev <revision>] [--package <declared-name>] [--as <alias>] [--target <name>]... [--project <dir>] [--offline] [--build-input <path>]... [--optional-build-input <path>]... [--dangerously-accept-all]
omega packages update [package-or-alias...] [--to <revision>] [--target <name>]... [--project <dir>] [--offline] [--build-input <path>]... [--optional-build-input <path>]... [--dangerously-accept-all]
omega packages <install|update> <--resume|--discard-review> [--project <dir>] [--offline]
```

Use `omega --check build.omg` to check every member returned by a workspace
Build. An unnamed check discovers a single enclosing `build.omg`. If a member
and its enclosing workspace each provide one, name the entry to check.

`--dangerously-accept-all` accepts every pending review decision unread,
resumes and publishes. `omega.lock` records each acceptance exactly
as a hand edit of the review document would. Automatic resume uses the saved
proposal's targets and build inputs, not new overrides.

`--offline` limits package acquisition to local sources and cached, recorded
Git pins. It does not refresh selectors or sandbox later program execution.
`run` and `psi inspect` do not accept this flag.

`--target` names a target and may repeat; duplicates are removed. Each named
target is compiled and published separately, into
`<build dir>/<target>/` when more than one is named, with one result per target.
The settled design compiles every provided target when none is named, and
checks every target's bodies either way
([multi-target compilation](../../wiki/spec/build/configuration.md#multi-target-compilation)).
Today a missing `--target` checks target-neutrally and compiles for the host;
the pipeline route items on the task board close that gap.

The compile command's exit status is the
[compiler request](../../wiki/spec/build/compiler_request.md#validation-and-failures)
halt value: 0 when the requested product is complete, 1 for a rejection, and 2
(`Incomplete`) when compilation stopped at a named private provision, such as
a proof-search limit, with no verdict on the source. With several targets it
exits 2 only when every refused target is incomplete; any rejection exits 1.
Argument errors exit 64 (`EX_USAGE`) before compilation starts. `omega run`
returns the program's exit status on completion, 200 on compilation or execution
failure, and 202 when compilation stops at a named private provision.

A single `omega run` without `--outputs` exits with the interpreted program's own status; 203 when the
program crashes (the cause is reported, since a process cannot present the
native trap signal without raising it); and 200 otherwise: `UNAVAILABLE` when a
provider, host adapter or interpreter capability is missing and refused before
the program's first instruction, `FAILED` for an execution error after it (its
buffered output is lost), or execution that stops without a process result.
Source interpretation uses Build, package, trust, provider and entry admission
and lowers the program to Psi. `--keep` keeps `program.oterm` and the
interpreter's streams, work and effect receipts, never a native image. A program that binds
separately produced components is refused during compilation for interpretation
(`Psi compile FAILED`, status 200), since those components only run as
native images. Streams are forwarded afterwards, not live.

Compilation emits requested products and diagnostics, not debug dumps.
`--timings` prints the command timeline and total elapsed time to stderr.
For source builds it also prints the measured Product stages with their input
and output forms, boundary work counts, and throughput rates. Each phase row
sums its recorded durations and gives the number of measurements in `[n=…]`.
`--timings-tsv` prints the same measured phases as tab-separated values to
stderr starting with a `# omega-timings-tsv/1` header row. Nested phases and
parallel workers can cover the same elapsed interval. Use the command timeline
for wall time.
`--report-file <path>` writes the compile report (product, target, summary and
publication lines) to a plain-text file. For a native publication, it includes
the launchable executable path, the program’s process-exit capability and the
target’s trap presentation. A verifier can launch that path and use the two
observations to interpret the process status.
The requested product decides the required proof and installation records. See
the
[compiler product contract](../subsystems/compiler/README.md).

`omega --version` reports the compiler version, source commit (when the
packager supplies it) and Rust host target. Release bundles carry their
library beside the executable; Cargo development builds fall back to the
checkout. See [release packaging](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tools/release/README.md#build-a-relocatable-bundle)
for installation layout, explicit library selection and relocation tests.

`omega psi inspect --artifact <file>` reads an existing portable Psi artifact
file, decodes it canonically, validates its meaning, and prints
its module and placed-input list. It takes no source, machine or target flags
and neither prepares packages nor executes. An invalid or noncanonical
artifact returns status 1; inspection grants no runtime authority.

A host can pass `--max-psi-input-bytes <bytes>` to inspect, run, or compile
a saved artifact. The CLI refuses an oversized file before decoding it.
Compiling saved Psi to native code requires the trusted producer’s exact
manifest identity through `--trusted-artifact`. For interpretation, see the
[CLI implementation status](#command-surface).
With `--emit-psi`, `--max-psi-output-bytes <bytes>` limits the new artifact.
If it exceeds the quota, an existing destination keeps its previous contents.
Omitting either option leaves the encoded byte count uncapped for that operation.

Inspecting from source also accepts `--output <file>` to save the canonical
artifact for later inspection. For a saved artifact, use
`--emit-observation-profile <new-file>` to write its canonical TerminalTraceV1
profile. A receiver uses `--verify-observation-profile <file>` to reconstruct
the profile from the decoded program and compare every byte. A mismatch exits
with status 1. When supplied, `--max-psi-input-bytes` applies to each input file.

### Process counters

Run `./target/release/xtask bench stats --only source/foundation/arena/build.omg --runs 3`
to print each build's `--stats` report, including stage timings and, on Linux
with procfs, peak RSS and minor and major faults. Each run starts a new
compiler process. Output goes under `build/bench-out/stats-<run>` by default.
Use a fresh `--out-dir` to avoid reusing previous outputs.

Build with `mbx build --release -p omega --features allocation-stats` to add
`allocation_requests`. This counts Rust global allocator calls to allocate,
allocate zeroed or resize, including startup and worker threads through the
stats snapshot. It excludes frees, direct foreign allocations and children.
The profiling binary updates an atomic on every request even without
`--stats`. Rebuild without the feature for timing runs. Ordinary binaries
use mimalloc directly.

## Bundled Psi proofs

[The emitter](src/stdlib_bundle.rs) builds a target-specific `core.psi` from
[the runtime imports](src/stdlib_bundle/core.omg) and a supplementary
`system.buffers.psi` from [the typed buffer roots](src/stdlib_bundle/buffers/main.omg)
alongside each catalog package's Product. Programs can import core modules
directly or instantiate `DynamicBuffer` across common primitive and
word-aligned record widths while reusing verified proofs.

Build the emitter and CLI together, then emit the bundle beside the CLI.
Without a target argument the emitter uses the host target.

```sh
mbx build --release -p omega --bin omega --example emit_stdlib_psi
target/release/examples/emit_stdlib_psi target/release/stdlib
```

A verified Build artifact skips compilation of that dependency's Build.
The Build still executes. For the Product, the compiler checks the core and
selected package ledgers against the compiler, target and captured sources.
An unavailable or invalid required ledger sends the Product through cold
checking. Each candidate saves proof search only after its premises and
proof verify. Consumer specializations outside the inventory take the
ordinary path. Use `OMEGA_STDLIB_PSI_DIR=off` for a cold comparison and
choose a new `--emit-psi` destination for each run to exclude previous output.
