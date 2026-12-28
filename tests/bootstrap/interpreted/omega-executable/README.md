# Omega source to an Alpha executable

This gate connects the Epsilon-written bootstrap compiler to its parser and
Alpha tape encoder through the request pipeline. The gate builds a canonical
compiler request v1: one application package containing
[program.omg](../../conformance/omega/program.omg) as a single `.omg` file,
empty edges, the `alpha_bootstrap_tape` product on the `alpha_bootstrap` profile,
and a BLAKE3 subject commitment. [main_compiler_request.epsilon](../../conformance/omega/main_compiler_request.epsilon)
checks the request structure and recomputes the commitment over the exact subject
bytes before executing a Build. A mismatch reports the first differing commitment
byte in request coordinates. The compiler outputs the unwrapped tape on
`Complete` or a single OCOUT V1 frame for an assigned failure code.
Unassigned diagnostics, including service ceiling violations, halt
without emitting bytes.

For a named or anonymous application with a local `build.omg`, the compiler executes
the Build and selects the exact Product file and machine bound to
`alpha_bootstrap::ProgramEntry`. A preparing Build can select a literal
`InterpretedBuild` entry in the same snapshot. Each handoff takes that
file out of Product scope and gives the next stage a fresh plan. Missing
files, cycles and invalid stages cannot fall back to `main`. After the
compiler verifies the registrations and service inputs, an application
without an executed Alpha binding reports `missing_entry` (Reject 11).
A binding for another target or one in an unused helper cannot supply it.

Default-build applications use the sole source file or `main.omg` and can
reach dependencies through Product edges. Supplied Build inputs remain
private to that scope even when both scopes use the same alias. D keeps local Builds outside
Product file ordinals and evaluates suppliers before their requesters.
Each executed Package declaration must match its owner. A ground Build
can register a Product dependency by canonical relative path within one
workspace when both member paths match their workspace lineage. With
an installed catalog, a Build can also register a bundled Product supplier
by name. A path cannot select that supplier. Each edge requires the
supplier's default alias and exactly one registration. Service grants
apply to their own Product edges. D checks the service declaration identity
and each edge crossed by a reachable call, including intermediary calls.

A preparing application Build may supply a workspace or installed package
to its successor. The successor imports that package through a Build-purpose
edge. Each handoff replaces this set. D checks all supplied edges against
executed registrations before compiling the Product. Using the same supplier
in the Product requires a Product edge and another registration by the final
Build. Preparing stages with service grants or provider selections and
staged supplier packages still return Incomplete.

The application and its Product suppliers can select concrete local
providers by service and target. Only a path of Product edges carries
a supplier's choices into the application. A Build-only dependency keeps
its choices private. D preserves declaration sites across staged handoffs
and checks every operation of each selected inline block, including rows
for other targets. Calls use the active target's selection and publish
the service's declared reach even if the body uses fewer services.

Application and dependency Builds can register local Unit requirements.
A parameterless requirement may use a forwarding adapter. Mutable fixture
parameters require an adapter. The adapter and its callback alias may live
in other files of the same package. D resolves each parameter in its own
file and checks arity, type identity and effects. Two records with the
same name in different files remain distinct. D checks these declarations
even in files imported only by the Build.

An open static callback can receive a requirement with `reaches none`.
A callback with that ceiling needs a service-free requirement, and an
adapter with that ceiling needs a service-free callback. The service
analysis checks each selected Product implementation against its ceiling,
including authored services and calls through helpers.
D checks group-specific provider selections and private filesystem
settings against the group created by that Build. A supplier may register
a blocking test with an explicit service list. Each service must resolve
in the requirement's file. The executable scalar and fixture callback
profiles still require supported effect comparisons. Ordinary publication
discards the checked test groups. It runs no tests, installs no group
providers in the Product and grants no filesystem access.
The smoke program
returns [42](../../conformance/omega/expected.txt).

The test [execution driver](execution_driver.delta) frames the Epsilon source
and sealed stdin for the interpreted Omega gate. Passing `--diagnostic` keeps
the retired raw-source adapter ([main.epsilon](../../conformance/omega/main.epsilon))
available for refusal tests:
`omega build tests/bootstrap/interpreted/omega-executable/cli/build.omg` (running the built binary with `"$OUTPUT_DIR" "$OMEGA_PATH_EPSILON_EXECUTION_DRIVER" --diagnostic`).

From the repository root on macOS arm64, Linux x86-64, or Windows x64 with Git Bash:

```sh
sh tests/bootstrap/interpreted/omega-executable/run.sh
```

The gate needs the Omega-built `omega_executable` gate binary, the checked-in
Alpha seed and standard shell tools. It streams the trusted
[Beta tape](../../../../bootstrap/beta/AUDIT.md) to the Alpha VM,
rebuilds Beta from source, uses the rebuilt Beta to build the Gamma evaluator
from source, and checks both tapes byte for byte against their pinned hashes.
It then runs those binaries to rebuild the Epsilon execution output through
the Gamma-written Delta compiler, verifies the Epsilon-written bootstrap
compiler and its request entry, packs the Omega source into the request, and
runs the output only if compilation succeeds. No Rust compiler or
host parser, typechecker, or code generator runs here. Shell and Omega helpers
only pack, run, compare, and save bytes. The separate
[Alpha-to-Beta gate](../alpha-beta-edge.sh) checks how the native seed binary
was built; this gate does not rebuild the seed.

The runner writes `program.tape` under ignored `build/omega-executable/`.
The unchanged host VM loads it directly. Intermediate evaluator and
source files stay there for
inspection. A failed build never overwrites the previous tape, so stale files
never count as a passing run; only the command's final exit status decides.

Default timeouts are 1,800 seconds for evaluator rebuilding, 14,400 seconds for
compiling Omega, and 30 seconds for running the emitted program. A timeout kills
the child process tree and fails the test. Override them with positive values in
`OMEGA_EXECUTABLE_RECEIPT_SECONDS` and `OMEGA_EXECUTABLE_OBSERVATION_SECONDS`
(the pinned hashes still apply), and set `OMEGA_EXECUTABLE_BUILD_DIR` to change
the output directory.

## Current compiler slice

[The bootstrap compiler's coverage and storage contract](../../../../bootstrap/omega/compiler/README.md)
is the source of truth for this gate. It accepts a nullary `u8` entry and checked
`u8`, `u32`, bounded-literal `u64`, `bool8`, and `u32 in Trapping` values in
parameters, locals, free calls, and same-owner parameterized transfers, along
with runtime comparisons and short-circuit Boolean logic. The compiler checks
every body and arm before emitting code; recursive ordinary calls and
unsupported constructs fail without writing a partial tape. Copy records,
zero-initialized affine locals, field writes, Unit completion, and scoped
record-reference parameters support the real SourceUnit clear helper. Arithmetic
covers proved unsigned ops, checked Trapping `u32` add/sub/mul and `u64`
add/sub, and Wrapping `u64` add/sub/mul. See the compiler README for exact
storage and borrow rules.

The compiled peer also provides `--omega-control`. It combines identifier
and digit [fixtures](../../independent/fixtures/prototype/README.md) with
[lexer_controls.omg](../../conformance/omega/lexing/lexer_controls.omg) to test ASCII
boundary values, high `u32` inputs, all bytes across four numeric bases, and
digit values at both ends of decimal, uppercase, and lowercase ranges.
[controls_control.epsilon](../../conformance/omega/lexing/controls_control.epsilon)
compiles that program plus parallel-transfer, comparison, short-circuit, and
refusal/reset tests, and runs every emitted tape on the Alpha seed. The compiler
has no special cases for this test.

The peer's `--omega-storage` test takes SourceId, SourceUnit, ModulePath
and their helpers from the same fixtures and
appends [storage_controls.omg](../../conformance/omega/storage/storage_controls.omg).
[controls_storage.epsilon](../../conformance/omega/storage/controls_storage.epsilon)
tests that program along with 11 generic storage programs, 36 rejections, and a
reset test, then runs all 13 emitted tapes. The helpers keep their zero and
full behavior and byte values while stating their guarded bounds explicitly.
Companion tests check captured index evaluation, pure guarded entry checks,
reference forwarding, and disjoint mutation. Negative tests cover overlapping
mutating calls in an earlier argument, stale entry facts, mutating guards, and
local-backed tail borrows. These single-file tests do not cover full package
support.

The route selects `main` (the machine bound by `alpha_bootstrap::ProgramEntry`).
You can test another Omega file without changing the compiler:

```sh
sh tests/bootstrap/interpreted/omega-executable/run.sh --source path/to/program.omg --expect 7
```

`--expect-compile 1` expects a compiler rejection; `--expect-compile 2` expects
an unsupported construct. Both require exact failure output: one closed OCOUT
frame on the request route, or no tape on the diagnostic route. Those exit codes
belong to the test harness, not the OCOUT wire format. Resource and internal
errors stay distinct from successful builds.

Every run rebuilds the same pinned 719,068-byte Epsilon execution output from
the same request. Set `OMEGA_EXECUTABLE_RECEIPT_CACHE=<file>` to share one
rebuild across the test matrix; cached bytes are still hash-checked, and
`OMEGA_EXECUTABLE_RECEIPT_SECONDS` still bounds a cold rebuild.

## Regression controls

```sh
sh tests/bootstrap/interpreted/omega-executable/run.sh --controls
sh tests/bootstrap/interpreted/omega-executable/run.sh --controls-b
sh tests/bootstrap/interpreted/omega-executable/run.sh --controls-c
sh tests/bootstrap/interpreted/omega-executable/run.sh --controls-d
sh tests/bootstrap/interpreted/omega-executable/run.sh --controls-e
sh tests/bootstrap/interpreted/omega-executable/run.sh --controls-f
sh tests/bootstrap/interpreted/omega-executable/run.sh --controls-g
sh tests/bootstrap/interpreted/omega-executable/run.sh --controls-h
sh tests/bootstrap/interpreted/omega-executable/run.sh --controls-i
sh tests/bootstrap/interpreted/omega-executable/run.sh --controls-j
```

These ten suites reuse one compiler instance across 89 cases split across
[controls.epsilon](../../conformance/omega/matrix/controls.epsilon),
[controls_b.epsilon](../../conformance/omega/matrix/controls_b.epsilon),
[controls_c.epsilon](../../conformance/omega/matrix/controls_c.epsilon),
[controls_d.epsilon](../../conformance/omega/matrix/controls_d.epsilon),
[controls_e.epsilon](../../conformance/omega/matrix/controls_e.epsilon),
[controls_f.epsilon](../../conformance/omega/matrix/controls_f.epsilon),
[controls_g.epsilon](../../conformance/omega/matrix/controls_g.epsilon),
[controls_h.epsilon](../../conformance/omega/matrix/controls_h.epsilon),
[controls_i.epsilon](../../conformance/omega/matrix/controls_i.epsilon), and
[controls_j.epsilon](../../conformance/omega/matrix/controls_j.epsilon). They cover:
zero and max byte outputs; constant-folded arithmetic and valid and invalid
bitwise/shift ops; multiple declarations and non-first entry selection;
duplicate names and missing entry; out-of-range and oversized decimals;
overflow, underflow, division and modulo by zero; out-of-width and overflowing
shifts; invalid unselected bodies; unsupported paths, unary `-`, expressions,
and return types; bodies with only nested declarations; digit separators; bad
syntax; and compiler reuse after errors. Control-flow tests cover call
statements and grouped terminal calls with exact tape checks; subjectless and
literal-subject transitions into nested machines; folded Boolean comparisons,
logical ops, and `!`; folded Booleans rejected at `u8` return; operator type
mismatches (`&&` on anonymous numbers, `<` with a Boolean, `!` on a number,
`==` across types); forward callees; nested name lookup; unresolved call/state
targets; arity mismatches; empty states; unmatched subjects; duplicate state
names; unreachable code after a transition; receiver and `self` calls;
parameterized transfers; first-match ordering; non-Boolean guards; mismatched
arm types; fractional anonymous division; unsupported shifts/bitwise ops;
ungrouped terminal calls; sequential call statements; and wildcard arms before
literal arms. Every rejection must leave the tape empty and unsealed. Before
running each emitted tape, the harness compares its bytes against the expected
literal tape (it never executes the expected bytes directly).

The ten-way split exists for evaluator memory limits, not compiler limits: each
suite runs in a fresh evaluator process. It predates the V5 pair-arena expansion
(the old 40,265,318-node arena hit status 252 before finishing half the matrix).
Every part finishes with the same `20 + 22` build, byte `67`, and tape check,
verifying the same output and running the emitted program.

## Bound customer entries

Every selectable entry file is pinned: `main_compiler_request.epsilon`, `main.epsilon`, and
the ten control files are test inputs prepended on top of the compiler bundle,
never part of its source manifest.

| Entry | Bytes | SHA-256 |
| --- | ---: | --- |
| `main.epsilon` | 1,769 | `bace9f5a9c53b50e06a263717aaf52001f1da909c0ed4240faeea4a7f5480f0f` |
| `main_compiler_request.epsilon` | 21,962 | `622adb33f23bdf9ca90d11cf94d2f6277926aa987184e50875c67a7d3048757d` |
| `controls.epsilon` | 3,561 | `34b3d127ce2ac66d579e24f0bdc54c1de87e7353b4103bbdf446e0b4bbd807c8` |
| `controls_b.epsilon` | 3,415 | `a203b581fa3ef00b269a260ba70f5a106451343646c11b2506a2becd986861e0` |
| `controls_c.epsilon` | 2,856 | `4fa109fa4980fd28815ef66d112a2199f63b23a5c401f9c51e220389f84911a6` |
| `controls_d.epsilon` | 2,874 | `2c9f887ad27ec4c44f711a421832cd1a8a606ea62c3f6c187b4bf00ca4d815ed` |
| `controls_e.epsilon` | 2,817 | `3b849f35037467ec06a520029857d9d1ff0b6a69153259297cecbf70f5cbe148` |
| `controls_f.epsilon` | 4,487 | `5b8cf40774b4363385833c5ab60526706df1453aee003d0fbe766fa8610d7d59` |
| `controls_g.epsilon` | 3,197 | `2f509f0301fa358fd524c9aea1ec4a02d9e2a449fec9db82e43427ee23167c5b` |
| `controls_h.epsilon` | 8,386 | `bd9b4b859b445bb85aaf1b6bf39869c3756d6e6096478c1644ed7dc4629a2444` |
| `controls_i.epsilon` | 3,776 | `9949699e2cbe09335c8b71887f7ca97e86233f4474e542c5963fcd600381fc66` |
| `controls_j.epsilon` | 5,603 | `aab5a0d89d66eb2cebabffc5d9b6d29dfabbe5a6151402a37329f02347a8dade` |

The shell checks that all selectable files exist. The Omega executable gate checks the selected entry's identity before packing. Each run appends the chosen entry to the pinned compiler bundle and prints the combined size and digest without maintaining a second hash table.

## Execution boundary

This is a component-level regression test, not the final
[standalone compiler interface](../../../../wiki/spec/build/compiler_request.md).
It uses the private Epsilon output format and does not implement package
resolution, Build evaluation, general ProgramEntry selection beyond `main`, full
Omega checking, or a refinement proof. `main_compiler_request.epsilon` is the main entry
for the `alpha_bootstrap_tape` compiler request/OCOUT slice; `main.epsilon` stays pinned
for `--diagnostic`.

[controls_values.epsilon](../../conformance/omega/values/controls_values.epsilon) uses
an internal entry selector to test parameter, local, and call lowering plus
negative cases, emitting length-framed tapes for Alpha execution.
`tests/bootstrap/compiled_vm/source_test/build.omg` (`--omega-values`) builds that
path from source and saves the packed compiler, input, request, and output
(historical timings stay tied to their original sources). This test is separate
from public compiler request validation.

The peer's `--omega-utf8` test combines the [decoder fixture](../../independent/fixtures/prototype/characters.omg)
with SourceUnit's append and read operations.
[utf8_controls.omg](../../conformance/omega/lexing/utf8_controls.omg) tests 28 valid
and invalid UTF-8 cases plus an out-of-range index.
[controls_arithmetic.epsilon](../../conformance/omega/lexing/controls_arithmetic.epsilon)
tests arithmetic limits, six overflow/underflow traps, left-operand capture
across a mutating right operand, short-circuiting, reference forwarding, and
recovery after errors. Wrapping tests cover all 64 bits, preserve the left value
across a mutating right call, and reject mixed policies and implicit casts.
Nested crash tests cover declared and inferred routes, disconnected helpers,
cyclic transfers, contract ordering, and recovery. Terminal-call tests cover
precedence, grouping, nested calls, left-to-right argument order, skipped and
taken crashes, borrows, blocking markers, and entry preconditions. Unsupported
indexed types return a coverage refusal; unknown names in checked scalar
operands stay source errors. Every rejection leaves the tape empty and unsealed.
Transition predicates also test keyword-spelled locals, lookups in uncalled
machines, and Boolean literal selection.

Type-cast batches compare combined and parenthesized domain additions, run a
mutating operand once, and trap on overflow while preserving full 64-bit
unsigned values.

Each batch uses a fresh evaluator process to cap memory use. The first receives
the full decoder source; each refusal batch reuses one compiler instance and
ends with a valid build. The harness runs every emitted tape,
distinguishing Linux SIGILL from normal exits.

`omega run tests/bootstrap/independent/cases/directory_names/build.omg -- CONSTRUCTOR --case predicate-effects-ordered`
tests ordered subjectless Boolean predicates against an executable compiler. The
`predicate-*` cases test the product's three-field `same_type_form` guard with
each answer-changing mutation, first-match order, single and short-circuit guard
evaluation, checked nested arrivals, and ill-typed unselected arms. Every
refusal requires an exact error and no tape. Coverage via a wildcard or literal
`true` works; broader coverage proofs return `Incomplete`. The `sum-equality-*`
cases test case comparisons on the product's enum declarations. Four run the
complete `static_integer_is_valid` machine from a separate source unit on an
exact unsuffixed integer, an inexact integer, missing digits, and a suffix.

## Check a compiler fixed point

The default gate runs the emitted program with empty input. For a compiler,
supply a reviewed compiler request v1 file and its independently recorded SHA-256.
Choose a fresh build directory and leave the receipt cache unset for a cold run.

```sh
OMEGA_EXECUTABLE_BUILD_DIR="$PWD/build/omega-self-build" \
  timeout 48000 sh tests/bootstrap/interpreted/omega-executable/run.sh \
  --fixed-point-request "$compiler_request" --request-sha256 "$request_sha256" < /dev/null
```

The gate checks the Alpha invocation and subject commitment, then passes
the same request bytes to Omega-in-Epsilon, the resulting Alpha-hosted
Omega-in-Omega compiler, and its self-compiled successor. Each successor runs on the audited host seed. Both must exit zero
with empty stderr and a nonempty tape. Only when Omega-in-Omega reproduces its own
bytes does the gate publish `fixed-point/` with `compiler_request.bin`,
`omega0_compiler_bytecode.tape`, `omega_compiler_bytecode.tape`, and
`manifest.json`. A previous bundle prevents a rerun in that directory.

By default, the Epsilon evaluator receives a four-byte
length, the Omega-in-Epsilon source with its entry, the entire compiler request and
a copy of the installed core image. The gate captures the core sources in
`source/library/core` independently and pins the image in the entry
with its little-endian u32 length and 32-byte BLAKE3 digest. Omega-in-Epsilon checks
the complete suffix before using any of its revision or source bytes.
The generated Gamma program therefore needs only the 36-byte record. It checks every owner’s core revision and each
applicable default revision before running any Build. Only this private
image supplies the implicit core role. The public frame still ends at
the invocation, and the bare entry rejects trailing bytes. The manifest
binds the image and the resulting customer by size and SHA-256.

The gate also projects each entry in the installed `packages.tsv` into
a complete package row. To keep the generated Gamma source within its
limit, the compiler entry stores only the little-endian u32 length and
32-byte BLAKE3 digest of each row. Before running any Build, D recomputes
both over each complete bundled owner, including the library identity,
catalog directory, resolution fields, file flags and snapshot bytes.
Only the matching `system` owner receives the system role. Its Build
can select Alpha providers for `ProcessExit` and `Console`. D retains
these choices along Product edges and checks for duplicates per target.
Provider selection alone grants no process entry authority. Other suppliers
such as `hardware` remain ordinary packages. The catalog adds no bytes to the
request or the core appendix. Both Build and Product registrations use
the same verified catalog.

For a fixed-point deployment, the host checks the caller’s SHA-256 pin and
the canonical Alpha invocation before embedding that invocation in D’s
entry. D independently checks the subject commitment and matches the
complete invocation before compiling an authored entry with the selected
Alpha process providers. This binds the process to the approved request
without hashing the whole subject twice in D. The bare adapter, an ordinary
catalog deployment and default main receive no process grant. A different
valid request cannot reuse the grant.

Up to 128 MiB in total, the gate uses the Gamma interpreter. Larger inputs
up to 192 MiB use the Linux x86-64 deployment profile. The gate first
checks the same Epsilon receipt. It then builds the Linux Gamma compiler
from Alpha and Beta with live pairs and publishes that receipt with the
deployment input guard. The temporary build is private to the check.
Both successors still run on the audited Alpha seed. The verified
manifest records which evaluator ran D.

On Linux x86-64, add `--compiled` to the fixed-point command to compile D
through [the mixed route](../../route/). This starts a cold native build
with live pairs and the construction profile. The route compiles the same
customer as source. The 192 MiB input limit now covers only the request and
installed core. The standard Delta compiler still builds the Epsilon
compiler. For the subject alone, the route uses the constructor’s
[packed literal lowering](../../independent/delta/delta_literal_compiler/)
and matching compact support. This keeps the installed snapshot literals
within the 128 MiB Gamma output limit. The gate checks the original compiler,
support and Epsilon closure against its pins, derives the packed pair from
those inputs and compares both files. It also checks the route’s source,
input and observation hashes. The interpreted receipt cache is unused. The gate
records `compiled-linux-live` and applies the same two successor checks.
`OMEGA_EXECUTABLE_OBSERVATION_SECONDS` covers the whole cold route.

To frame the working compiler capture for this gate, run

```sh
omega build --build-dir build/construct tests/bootstrap/independent/construct/cli/build.omg
./build/construct/omega-program --compiler-request --input build/compiler_request.bin
```

Supply the printed SHA-256 and request path together. This mode encodes the
captured files and authored Builds directly as compiler request v1. The default
[closed-set packet](../../independent/WHOLE_REQUEST.md) remains specific to
its own constructor. The capture uses content-derived workspace identities
and the explicit Product graph. The implicit core snapshot binds each
package's core identity and supplies the default Build revision where needed.
It has no owner row unless it participates in the graph. The receiver must
verify those identities against the admitted toolchain before running Builds.
This capture does not establish acquisition provenance
or execute Builds. The optional Python `blake3` module speeds large commitments.

[D](../../conformance/omega/main_compiler_request.epsilon) and the
[Alpha entry](../../../../source/application/execution/alpha_entry/alpha_entry.omg)
allow a 192 MiB subject and 1 MiB invocation plus the 16-byte header.
D checks the staging limit on the immutable console input view and keeps
request offsets relative to the start of that view.
Alpha indexes up to 8,192 files and 8,192 Product edges. These provisions
cover framing only. The enclosing evaluator has its own input and heap
limits. The compiler still requires
dependency registrations and a staged Build to select `entry_start`. Product admission, shared product tests
and blank-host reconstruction remain open. See the
[bootstrap contract](../../../../bootstrap/CONTRACT.md).
