# Omega source to an Alpha executable

This gate connects the Epsilon-written bootstrap compiler to its parser and
Alpha tape encoder through the request pipeline. The gate builds a canonical
OCREQ V1 request: one application package containing
[program.omg](../../conformance/omega/program.omg) as a single `.omg` file,
empty edges, the `alpha_bootstrap_tape` product on the `alpha_bootstrap` profile,
and a BLAKE3 subject commitment. [main_ocreq.epsilon](../../conformance/omega/main_ocreq.epsilon)
runs the compiler's `OmegaRequestStructure::check` validation, extracts the root
package's single `.omg` file, compiles it, and outputs the unwrapped tape on
`Complete` or a single OCOUT V1 frame on failure. Only `alpha_bootstrap_tape`
with a single-file default-build application and no dependencies is supported; otherwise valid requests fail
with `malformed_request` at the first unsupported offset. The target's
ProgramEntry rule fixes the entry machine name to `main`, so the route—not an
adapter—selects the entry. The emitted tape halts Alpha with `main`'s return
value, expected to be [42](../../conformance/omega/expected.txt).

The test [execution driver](execution_driver.delta) frames the Epsilon source
and sealed stdin for the interpreted Omega gate. Passing `--diagnostic` keeps
the retired raw-source adapter ([main.epsilon](../../conformance/omega/main.epsilon))
available for refusal tests:
`python3 gate.py "$OUTPUT_DIR" "$OMEGA_PATH_EPSILON_EXECUTION_DRIVER" --diagnostic`.

From the repository root on macOS arm64, Linux x86-64, or Windows x64 with Git Bash:

```sh
sh tests/bootstrap/interpreted/omega-executable/run.sh
```

The gate needs Python 3, the checked-in Alpha seed, and standard shell tools
(plus `codesign` on macOS). It stamps the trusted
[Beta tape](../../../../bootstrap/beta/AUDIT.md) into the Alpha container,
rebuilds Beta from source, uses the rebuilt Beta to build the Gamma evaluator
from source, and checks both tapes byte for byte against their pinned hashes.
It then runs those binaries to rebuild the Epsilon execution output through
the Gamma-written Delta compiler, verifies the Epsilon-written bootstrap
compiler and its request entry, packs the Omega source into the request, and
stamps and runs the output only if compilation succeeds. No Rust compiler or
host parser, typechecker, or code generator runs here. Shell and Python helpers
only pack, stamp, run, compare, and save bytes. The separate
[Alpha-to-Beta gate](../alpha-beta-edge.sh) checks how the native seed binary
was built; this gate does not rebuild the seed.

Outputs go to ignored `build/omega-executable/`, including `program.tape` and
`program.exe` (the host Alpha VM carrying the emitted tape, not native machine
code lowered from Omega). Intermediate evaluator and source files stay there for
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
`u8`, `u32`, bounded-literal `u64`, `bool`, and `u32 in Trapping` values in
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

These ten suites reuse one compiler instance across 83 cases split across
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
zero and max byte outputs; constant-folded arithmetic and rejected anonymous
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

Every selectable entry file is pinned: `main_ocreq.epsilon`, `main.epsilon`, and
the ten control files are test inputs prepended on top of the compiler bundle,
never part of its source manifest.

| Entry | Bytes | SHA-256 |
| --- | ---: | --- |
| `main.epsilon` | 1,773 | `b00055a485ceea91c7a9da3d2f67300781cd2b26f0622d6f06b4605b74d58610` |
| `main_ocreq.epsilon` | 12,706 | `55d3dc3b0e69e1b8bbf51192859bd30652c4902063f26b86a6a01cf4bf0d25c7` |
| `controls.epsilon` | 3,565 | `4cfbf5e948782e914c31b30655cf78ca79bb9353024261b61402b1bb0f6c6fac` |
| `controls_b.epsilon` | 2,830 | `92beaa488636420bc7596f7415384839c3701c30d4bdbcdbe033b8c9166a3f07` |
| `controls_c.epsilon` | 2,860 | `4e23cb403427b9e96c395315e7a1f9d167214669c0fce07faf66f92478b84399` |
| `controls_d.epsilon` | 2,878 | `a75723d53d4366d8eba8b86ee9ce6401b01c82418cadb5f5fae64c1e2353dd08` |
| `controls_e.epsilon` | 2,821 | `9a4d7838d911e30847c8cc22af663b3a03cb2482088dc528faee25b9400fa690` |
| `controls_f.epsilon` | 4,491 | `cf7dd51f28fcd56a3f0e18733bc01990e9a1acc439023fa48e15a651d59cffe7` |
| `controls_g.epsilon` | 3,201 | `74a92e41fca2c8c7faf5b593752ed276fa25434058fcd4bfcf9f591bf637c97a` |
| `controls_h.epsilon` | 8,390 | `3b751d84fc3c60a1fe10b6c3377ab89f1e1cbdb7338b8e4cced79f6f2f06144d` |
| `controls_i.epsilon` | 3,780 | `8db11826d19b81e865a0be017c65ab986608152fa3c502ab0bb16147c1238f8a` |
| `controls_j.epsilon` | 5,607 | `5a003291395b9138a33b0dd491f5fbed88966b9ebdc7aa823a800c5ec5f952f2` |

`tools/bootstrap/omega/compiler_env.sh` verifies each entry's hash before
packing, and `tests/bootstrap/interpreted/omega-identity.sh` tests failure cases.
Each run appends the chosen entry to the pinned compiler bundle and prints the
combined size and digest without maintaining a second hash table.

## Execution boundary

This is a component-level regression test, not the final
[standalone compiler interface](../../../../wiki/spec/build/compiler_request.md).
It uses the private Epsilon output format and does not implement package
resolution, Build evaluation, general ProgramEntry selection beyond `main`, full
Omega checking, or a refinement proof. `main_ocreq.epsilon` is the main entry
for the `alpha_bootstrap_tape` OCREQ/OCOUT slice; `main.epsilon` stays pinned
for `--diagnostic`.

[controls_values.epsilon](../../conformance/omega/values/controls_values.epsilon) uses
an internal entry selector to test parameter, local, and call lowering plus
negative cases, emitting length-framed tapes for Alpha execution.
`python3 tests/bootstrap/compiled_vm/source_test.py --omega-values` builds that
path from source and saves the packed compiler, input, request, and output
(historical timings stay tied to their original sources). This test is separate
from public OCREQ validation.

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
ends with a valid build. The harness stamps and runs every emitted tape,
distinguishing Linux SIGILL from normal exits.

`tests/bootstrap/independent/cases/directory_names.py --case predicate-effects-ordered`
tests ordered subjectless Boolean predicates against an executable compiler. The
`predicate-*` cases test the product's three-field `same_type_form` guard with
each answer-changing mutation, first-match order, single and short-circuit guard
evaluation, checked nested arrivals, and ill-typed unselected arms. Every
refusal requires an exact error and no tape. Coverage via a wildcard or literal
`true` works; broader coverage proofs return `Incomplete`. The `sum-equality-*`
cases test case comparisons on the product's enum declarations. Four run the
complete `static_integer_is_valid` machine from a separate source unit on an
exact unsuffixed integer, an inexact integer, missing digits, and a suffix.
