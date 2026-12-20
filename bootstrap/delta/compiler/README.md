# Delta compiler

Delta is the typed, pure functional language above Gamma, providing nominal
algebraic data, exhaustive pattern matching, checked signed integers, immutable
bytes, forward and mutual recursion, and proper tail calls. It is kept small to
implement the Epsilon evaluator.

[`../LANGUAGE.md`](../LANGUAGE.md) is the specification.
[delta_compiler.gamma](delta_compiler.gamma) reads a Delta request, type-checks
declarations and expressions, and emits Gamma source that runs on the
[Gamma interpreter](../../gamma/interpreter/) or compiles with either
[Gamma backend](../../gamma/compiler/). See [the language stage](../README.md)
for available implementations.

The Delta compiler may know only Gamma, Delta, and its application profiles. It
may not encode Alpha, parse Epsilon, call a host translator, embed an
interpreter in its output, or add general runtime facilities.

## Retention inventory

| Retained child | Canonical role | Deletion condition |
| --- | --- | --- |
| `../LANGUAGE.md` | Normative Delta source and execution contract. | Replace only with a versioned contract and synchronized compiler/customer gates. |
| `delta_compiler.gamma` | Canonical request entry for the selected Gamma-authored compiler. | Replace only with a more complete immediately prior-rung implementation and synchronized composed identity. |
| `delta_compiler.composed` | Binds the complete source closure, packed support section, and selected evaluator tape. | Replace atomically with the source, support, and evaluator identities. |
| `implementation/` | Shared pipeline, checking, representation, lowering, normalization, and emission members, selected by their source manifest. | Replace only with a more complete immediately prior-rung implementation. |
| `support/` | Readable byte-runtime and both byte-application adapter members and their ordered manifest; ID 1 also admits the exact original three-member prefix. | Replace only with independently readable members bound the same way. |

## Selected staged Delta compiler

`delta_compiler.gamma` is the request entrypoint for the Gamma-authored Delta
compiler. It validates DCREQ, runs the compiler pipeline, and outputs either
Gamma source or a DCOUT failure frame on the Beta-authored Gamma evaluator.
`delta_compiler.composed` binds the full entry-plus-implementation bytes,
packed `support/` bytes (including the profile-1 prefix), and evaluator tape
under `GammaComposedV2`.

To verify the pinned hashes from the checkout root, build the repository's
xtask first. The helper uses `target/debug/xtask` by default, or the executable
named by `OMEGA_XTASK_BIN` for a separate build directory.

```sh
OMEGA_REPO_ROOT=$PWD
. tools/bootstrap/paths.sh
. tools/bootstrap/delta/compiler_env.sh
require_gamma_evaluator_identity && require_delta_compiler_identity
```

| Subject | Bytes | SHA-256 |
| --- | ---: | --- |
| `delta_compiler.gamma` request entry | 792 | `caaccc0f930aed311572dbcfa8ed66eae46ac279d42c85bbf6d2e249e46abcfd` |
| `implementation/implementation.gamma.sources` manifest | 11,470 | `c591a43cfa066a6c7683fbdf6e5cfae731d8dd1824a116b864bb3d362e654033` |
| `support/support.gamma.sources` manifest | 651 | `62f7e5c8d759d96b8b0f19dec1204a4701d52b62cf92fc7cda30e7f86700d8ce` |
| `delta_compiler.composed` record | 298 | `5540aa06b7ac0a22ff52d9d9512540d6ad26a28ca95dbc32947acf7d8ffde289` |
| Packed canonical closure | 153,076 | `44e0b1624e481806d63ce11566e52e884bee9ff78341d701aaf958c915e6eb51` |
| Packed support section | 4,303 | `72301f6d74beea9d6a3a0a86fe96eb90aae7571126474a7b3018eca0bfff5cc8` |

A digest identifies the exact bytes being compiled, not compiler correctness;
historical stress runs pin their own closure digests.

## Compact construction ropes

For a packed construction build, pass `--compact-ropes` to
`tests/bootstrap/independent/delta/delta_literal_compiler/cli/build.omg`
([`delta_literal_compiler.py`](../../../tests/bootstrap/independent/delta/delta_literal_compiler.py)).
This variant puts the [rope operations](literal-words/rope.gamma) in the bound
fourth member with the literal decoder and the construction adapter. Profile 2
skips the ordinary rope members in both sizing and emission. Profile 1 still
uses the original three members.

The compact representation stores up to seven bytes in one Gamma pair.
The first field holds the length, including any leading zero bytes. The
second holds the big-endian value in at most 56 bits. Both indexing and
publication use the length to recover every byte. A short concatenation
shifts the left value by the width of the right operand and adds the right
value. Both operations stay within the positive range of a Gamma word.

Longer values keep two nonempty children. Joining with an empty operand
returns the other operand unchanged. Only the input adapter can give a
longer node an empty left child, which marks a read from sealed input.

The [Epsilon deployment compiler](../../../tests/bootstrap/independent/epsilon/deployment_compiler/) ([Python](../../../tests/bootstrap/independent/epsilon/deployment_compiler.py))
can use the same representation while compiling a large embedded deployment.
It first reproduces the supplied Delta executable from the checked source.
It then uses the packed compiler and matching support for both the Epsilon
compiler and the generated application controls. The receipt records both
Delta executables and both support digests.

```sh
python3 tests/bootstrap/independent/epsilon/deployment_compiler.py \
  "$stages" "$work/compact-epsilon" --compact-ropes --source "$work/whole.epsilon"
```

For an existing Gamma application, use `--application` alone. The byte
representation was fixed when Delta compiled that application.

## Run the application profile checks

Build the native Delta and Gamma tools on Linux x86-64 and test both profiles
(comparing outputs, rejection coordinates, support checks, input limits, and
output limits; pass `--full-output` to verify the full 128 MiB profile-2 output):

```sh
work=$(mktemp -d)
tests/bootstrap/linux_x86_64/bootstrap --delta . "$work/host"
omega build --build-dir "$work/profiles-cli" tests/bootstrap/independent/delta/delta_profiles/cli/build.omg
"$work/profiles-cli/omega-program" "$work/host/program" "$work/host/gamma-compiler"
```

## Source organization

Start at `delta_compiler.gamma`, then read `implementation/pipeline.gamma`,
which sequences source checking, global catalogs, typing, profile checks, Gamma
lowering, body-height normalization, and emission:

- `implementation/boundary/`: DCREQ validation and DCOUT output;
- `implementation/checking/`: lexing, retained syntax and grammar, exact-name
  tries, declaration resolution, body typing, and application schema;
- `implementation/representation/`: expanded Gamma program, expressions,
  binding IDs, and expression heights;
- `implementation/lowering/`: Delta declarations and expressions lowered to
  that Gamma plan (calls, constructors, arithmetic, matches);
- `implementation/normalization/`: 255-list body-height enforcement and
  capture-safe helper extraction;
- `implementation/emission/`: Gamma serialization and bound support-member
  verification/copying in `support.gamma`.

[`checking/syntax/storage.gamma`](implementation/checking/syntax/storage.gamma)
tracks the cumulative syntax-byte budget shared by parsing and grammar (40
bytes per Gamma pair, excluding phase wrappers and later phases; see the
[syntax guide](implementation/checking/syntax/README.md#syntax-storage)).

Declaration resolution starts at
[`checking/declarations.gamma`](implementation/checking/declarations.gamma).
Under `checking/declarations/`,
[`functions.gamma`](implementation/checking/declarations/functions.gamma)
handles parameters and signatures,
[`data.gamma`](implementation/checking/declarations/data.gamma) handles
constructors and fields, and
[`types.gamma`](implementation/checking/declarations/types.gamma) handles
type-node resolution.

Body typing starts at [`checking/types.gamma`](implementation/checking/types.gamma)
and dispatches into [`checking/types/`](implementation/checking/types/README.md)
for IDs, expressions, branches, bindings, calls, and matches.

Global collection starts at
[`checking/collection.gamma`](implementation/checking/collection.gamma).
[`checking/names/`](implementation/checking/names/README.md) provides shared
exact-name construction cursors used by global collection, parameter cataloging,
and declaration resolution (which starts from census tries, keeps finished
nullary constructors, and replaces resolved payload/function rows). Downstream
phases receive ordinary tries and counted environments.

[`checking/environments.gamma`](implementation/checking/environments.gamma)
manages counted local environments and the 65,536 active-row limit, preserving
each role's conflict/annotation order and carrying names and counts together
across continuations.

Lowering starts at [`lowering/program.gamma`](implementation/lowering/program.gamma)
and builds a complete [`representation/gamma.gamma`](implementation/representation/gamma.gamma)
plan before writing output. [`normalization/`](implementation/normalization/README.md)
extracts over-height fragments while preserving evaluation order and binding
IDs. [`emission/program.gamma`](implementation/emission/program.gamma) first
counts total payload bytes (including support members and final LF) using
cached node extents without unfolding shared children, refusing outputs over
the profile limit (16,777,212 bytes for profile 1, 128 MiB for profile 2) with
DCOUT resource 12 in payload space 2 before writing a byte. Final-child closes
use a scalar counter, so unary projection chains allocate no continuation
frames.

`implementation/implementation.gamma.sources` lists all 65 shared files with
exact sizes and hashes; the materializer checks that manifest and prepends the
chosen entrypoint so the application marker comes first.
`support/support.gamma.sources` binds the runtime/adapter files packed into the
sealed-input support section. Scripts use `OMEGA_PATH_DELTA_COMPILER_SOURCES`,
`OMEGA_PATH_DELTA_COMPILER_SOURCE`, and
`OMEGA_PATH_DELTA_COMPILER_SUPPORT_SOURCES`. Reading the entrypoint alone does
not reconstruct the compiler.

`tests/bootstrap/interpreted/delta/staged-compiler/development_driver.gamma`
runs the same shared files on raw Delta source (plus the bound support section)
for frontend/lowering diagnostics only; the canonical entry never guesses raw
source or falls back to it.

## Implemented semantics

The compiler accepts the scalar core, immutable `Bytes`, arbitrary-field finite
data (`Int`, `Bytes`, or nominal fields), and exhaustive matches in authored
arm order. Constructor tags start at 0 in declaration order. A single-constructor
single-field type stores its field directly; multi-field records store a
right-nested product (matches bind the subject once even if fields go unused).
Multi-constructor types with any payload store `(pair tag product)` (nullary
constructors pad with 0); matches project tag and product once.

```text
(data Choice (Left) (Right))
```

uses scalar tags `Left = 0`, `Right = 1`. `Option` uses `Some 9 = (pair 1 9)`
and `None = (pair 0 0)`. Recursive `List` uses `(pair tag (pair head tail))`.
Matches must cover every constructor once in any order; nullary patterns may be
bare or parenthesized. Generated locals use `$m`, `$p`, and `$v` prefixes
(`$` is valid in Gamma but not Delta, preventing capture).

Checking runs in strict phase order:

1. **Source bytes & lexing:** Rejects any byte outside HT, LF, CR, and
   printable ASCII before lexing. Lexing validates identifiers, parentheses,
   operator tokens, comments (ending at CR, LF, or EOF), character/byte
   literals, and signed decimals (`INT64_MIN..INT64_MAX`, checking full
   spelling before range; bare `-` is an operator, not an atom). Identifier
   scanning validates tails in one pass, so later name-role checks only inspect
   the leading character and exact reserved words (`Int`, `Bytes`, keywords,
   and `bytes_*`; extensions like `IntX` are ordinary names).
2. **Parsing & grammar:** An explicit-stack tail loop builds a balanced tree
   of exact spans before grammar checks run, so a later unmatched parenthesis
   beats an earlier grammar error (missing `)` anchors at EOF; stray `)` at
   its byte). An iterative grammar worklist checks declarations, binders,
   types, expressions, and patterns using parser child spines and direct tail
   dispatch, enforcing the 1,024-level expression `parse_depth` cap (level
   1,025 returns `Incomplete` code 8 at that node's start).
3. **Global collection:** Visits all `data` declarations (required before
   functions) and functions in authored order using persistent bytewise tries
   (storing only present child edges, with unary nonterminal compression; see
   [name storage](implementation/checking/names/README.md)) and prefix-reusing
   cursors. Duplicates reject before row limits (codes 6–8). Row limits enforce
   65,536 total types (`Int`, `Bytes`, plus 65,534 nominal declarations — code
   2), 65,536 constructors globally (code 3), and 32,768 authored functions
   (code 4), stopping before allocating the over-limit row.
4. **Declaration resolution:** Starts cursors from census roots (keeping
   nullary constructors untouched and replacing resolved payload/function rows),
   checking declarations, constructors, and fields in authored order. Each
   parameter checks conflicts before its annotation, parameters precede the
   result type, and all declarations finish before any body runs.
5. **Body checking & profile schema:** Walks retained expression and pattern
   nodes via explicit continuations from each function's typed parameter
   environment, using immutable exact-name tries for `let` and match scopes
   (enforcing 65,536 active bindings and forbidding active shadowing while
   allowing reuse in disjoint scopes) and per-match coverage tries. See
   [body traversal and coordinates](implementation/boundary/README.md#body-traversal-and-coordinates)
   for exact error order. Only after all bodies pass does profile validation
   look up exact `main` bytes in the function trie and check
   `main : Bytes -> Bytes` (code 19 if missing at coordinate 0, code 20 at
   `main` on signature mismatch).

Every non-`main` function gets the injective `__d_` prefix so Delta names like
`input`, `read`, or `pair` cannot collide with Gamma builtins; `main` keeps its
evaluator name. Checked `+`, `-`, and `*` lower to hygienic nested lets that
evaluate operands left to right once and trap on signed overflow; `/` and `%`
use Gamma's zero-divisor and `INT64_MIN / -1` traps. `Bytes` lowers to an
immutable length-bearing pair rope with `$`-prefixed helpers (omitted when
unused) that check `0..255` in `bytes_single`, half-open bounds in tail-recursive
`bytes_get`, and `INT64_MAX` before allocating in `bytes_concat`. Tail calls
stay in Gamma tail position through `if`, `let`, and `match` (verified on a
100,000-node list in bounded call stack).

`ConformanceBytesV1` implements DCREQ framing, schema validation, and the
marked nullary Gamma adapter (handling empty/nonempty output, traps, and
input/output extent statuses). DCOUT covers request errors, source/lexical/
syntax errors (codes 3–5), duplicate globals (6–8), local/pattern conflicts
(9–10), unknown names/types (11–14), type/arity mismatches (15–16), match
errors (17–18), entry/schema errors (19–20), resource limits (source bytes,
`type_rows`, `constructor_rows`, `function_rows`, active environment, syntax
storage, `parse_depth`, payload bytes), and internal contradictions
(`InternalFailure` code 1 for invalid typing continuations at positive depth or
nonpositive argument counts; code 2 for negative emission counts at row 0).
See [`implementation/boundary/README.md`](implementation/boundary/README.md).
Positive metadata overflow, late replay mismatches, and malformed nonpair
frames remain raw evaluator failures and are never translated into DCOUT.

Normalization enforces Gamma's 255-list body limit while preserving exact
output for programs that already fit. Generated helpers, non-tail calls, and
heap allocations remain subject to Gamma's runtime limits; passing these gates
does not by itself close the full Delta bootstrap edge.

Test commands:
- `sh tests/bootstrap/interpreted/delta/staged-compiler/run.sh` (lowering and execution)
- `sh tests/bootstrap/interpreted/delta/normalization/run.sh` (body height and capture)
- `sh tests/bootstrap/interpreted/delta/request-boundary/run.sh` (request outcomes)
- `sh tests/bootstrap/interpreted/delta/resource-boundary/run.sh` (resource limits)
- `sh tests/bootstrap/interpreted/delta/frontend-boundary/run.sh` (frontend diagnostics)
- `sh tests/bootstrap/proofs/composed-artifact.sh` (composed identity and publication)
