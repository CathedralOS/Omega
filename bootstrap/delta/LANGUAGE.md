# Delta language

Delta is the typed, pure functional language used to build the Epsilon
interpreter and compiler. Two Gamma programs implement it: the
[interpreter](interpreter/) evaluates checked expressions, and the
[compiler](compiler/) lowers them to Gamma. Both share the same syntax and type
checker, with separate runtime limits.

## Source envelope

Delta source allows only HT, LF, CR, and printable ASCII bytes. NUL, DEL, bytes
above `0x7F`, all other control bytes, and Unicode BOMs reject before lexing at
their exact byte offset. No decoding, normalization, Unicode tables, or
locale-dependent rules exist.

Identifiers and digits use explicit ASCII ranges. Only space, tab, CR, and LF
count as whitespace. Line comments start with `;` and end at CR, LF, or EOF.
Other byte values must be built with literal escapes or `bytes_single`.

An identifier matches `[A-Za-z_][A-Za-z0-9_]*`. Type and constructor names
start with `A..Z`; function, parameter, and local names start with `a..z` or
`_`. Keywords and the five `bytes_*` built-ins are reserved. An integer literal
is an optional `-` followed by one or more ASCII decimal digits and must fit
`Int`.

## Program form

A Delta program lists algebraic-data declarations followed by typed function
declarations:

```text
program      := data-declaration* function-declaration+
data         := (data TYPE (CONSTRUCTOR TYPE*)+)
function     := (def NAME ((NAME TYPE)*) TYPE expression)
type         := Int | Bytes | TYPE
expression   := INTEGER | CHARACTER | BYTE_STRING | NAME
              | (if expression expression expression)
              | (let NAME TYPE expression expression)
              | (+ expression expression) | (- expression expression)
              | (* expression expression) | (/ expression expression)
              | (% expression expression) | (eq expression expression)
              | (lt expression expression)
              | (NAME expression*)
              | CONSTRUCTOR | (CONSTRUCTOR expression*)
              | (match expression (pattern expression)+)
              | (bytes_empty) | (bytes_single expression)
              | (bytes_length expression)
              | (bytes_get expression expression)
              | (bytes_concat expression expression)
pattern      := CONSTRUCTOR | (CONSTRUCTOR NAME*)
```

A `CHARACTER` is an `Int` written in single quotes: `'A'` and `65` have the
same type and value. It holds one printable ASCII byte or one escape (`\'`,
`\\`, `\t`, `\n`, `\r`, or `\"`; a double quote may also appear unescaped).
Parentheses, space, and semicolon inside quotes are literal bytes. Whitespace,
a parenthesis, a comment, or EOF must follow the closing quote. Empty, wide,
unclosed, or malformed character literals fail as syntax errors at the opening
quote (whole-source byte validation runs first).

A `BYTE_STRING` is an immutable `Bytes` value in double quotes containing
printable ASCII (except `"` and `\`) and the escapes `\n`, `\r`, `\t`, `\\`,
and `\"`. Empty literals are allowed. Raw control bytes, unknown escapes,
trailing backslashes, and missing closing quotes fail as syntax errors at the
opening quote (after source-byte validation). Whitespace, a parenthesis, a
comment, or EOF must follow the closing quote. Parentheses and semicolons
inside quotes are ordinary bytes.

Byte literals are expressions only -- never identifiers, type names, call heads,
or match patterns. They behave identically to other `Bytes` values with no
implicit conversion to `Int` or nominal types; other byte values use
`bytes_single`. They exist so the Epsilon-to-Delta compiler can emit readable
source without adding runtime primitives or artifact formats.

Programs end with a declaration, never a trailing expression. Declarations are
mutually visible, allowing forward and mutual recursion. Delta is monomorphic
and fully annotated (including every `let`), with no closures, higher-order
functions, mutation, effects, subtyping, or implicit conversions. Algebraic
data is immutable and nominal.

`Int` and `Bytes` are the only built-in types; all other types and constructors
are declared in source. Functions and constructors accept arbitrary arity
regardless of Alpha's register count.

Delta has four grammar-separated namespaces: types, constructors, functions,
and local values. Global names are unique within their namespace (constructors
are globally unique because uses are unqualified). The same spelling may name
both a type and a constructor or a function and a local, because grammar
selects the namespace. For example, `(data Token (Token
Int))` is well formed, and in `(f f)` the head names global function `f` while
the argument names local `f`. Delta has no function values.

Parameters, `let` binders, and pattern binders share the local namespace, and
shadowing an active local is forbidden. Parameters of a function must be unique.
A `let` checks its initializer in the outer scope, and its binder is active
only in the body. Pattern binders must be unique within the pattern, cannot
shadow outer locals, and live only in their arm; duplicate pattern names are
errors, not equality tests. Disjoint arms, branches, and sibling scopes may
reuse names because they are never active together.

Compilation collects all global declarations first and rejects any later
duplicate in that namespace. It then resolves declaration types and checks
bodies with scoped local environments, reporting any local conflict at the
later binder. Lookup never silently picks a first or last duplicate.

## Static semantics

The checker resolves every type, function, constructor, variable, and pattern
against its declaration, verifying arities, operator operands, call arguments,
result types, match scrutinees, pattern constructors and bindings, and arm
result types.

Every `match` over an algebraic type must be exhaustive: duplicate arms, wrong
type constructors, and missing constructors are rejected, so checked programs
have no runtime "no arm matched" state.

Historically, a temporary type checker omitted exhaustiveness while the
interpreter returned `Int` zero when no arm matched. Both now enforce it (the
checker rejects incomplete matches and the interpreter traps on impossible
states), illustrating why differential agreement alone cannot prove a rule both
sides omit. The direct compiler is the source of truth for static checking.

## Evaluation

Evaluation is pure, strict, and left-to-right. `if` evaluates only the taken
branch; `match` evaluates its scrutinee once, then the matching arm; calls
evaluate arguments left to right once before entering the callee. Proper tail
calls are required so terminating tail recursion cannot overflow a return stack.

`Int` is a checked signed 64-bit integer. `eq` and `lt` return `0` or `1`; `if`
treats `0` as false and any nonzero integer as true.

`Bytes` is an immutable finite byte sequence, not an algebraic list or raw
address. The five `bytes_*` built-ins are closed: `bytes_empty` and
`bytes_single` build sequences, `bytes_length` returns `Int`, `bytes_get`
returns the byte as `Int`, and `bytes_concat` concatenates two sequences. Every
`Bytes` has a nonnegative `Int` logical length: `bytes_empty` and `bytes_single`
maintain this, and `bytes_concat` traps before allocating if the exact sum
exceeds `INT64_MAX`, keeping `bytes_length` total. Implementations may use flat
views for input and chunks or ropes for output without exposing storage layout.

Authored runtime traps are limited to:

- signed `+`, `-`, or `*` overflowing `Int`;
- `/` or `%` dividing by zero or computing `INT64_MIN` with `-1`;
- `bytes_single` receiving a value outside `0..255`;
- `bytes_get` receiving a negative or out-of-range index;
- `bytes_concat` exceeding logical length `INT64_MAX`.

Out-of-range integer literals are compile-time rejections, not runtime traps. A
corrupt private `Bytes` descriptor, impossible checked state, or replay
mismatch is `InternalFailure`; heap, stack, input, or output exhaustion is
`Incomplete`. Neither is a Delta trap.

The compact `Bytes` primitive is structurally required: representing a 4 MiB
input as `Cons(Int, Bytes)` nodes at 16 bytes each would need 64 MiB on a
16 MiB oracle heap.

Divergence stays divergence. Step counts are not Delta semantics: an evaluator
may bound steps for diagnostics, returning `Incomplete`, which proves neither
rejection nor divergence.

## Compiler-application profile

Delta has no byte-I/O operations; its semantics ends at a pure return value. A
compiler-generated Gamma adapter connects that value to sealed input and output
rules, selected by a closed application-profile ID sent beside the Delta source.
That ID is part of compilation identity, never Delta syntax, a host flag, or a
filename convention.

A version-1 request is one length-delimited byte sequence:

```text
0..7    [44 43 52 45 51 01 00 00]  (`DCREQ`, version 1, reserved)
8..11   application-profile ID, little-endian u32
12..15  Delta-source byte length, little-endian u32
16..    exact Delta-source bytes; exact end of request
```

The compiler's embedded metadata defines valid profile IDs: `1` selects
`ConformanceBytesV1` and `2` selects `ConstructionBytesV1`; `0` and all other
IDs reject. Adding an ID keeps envelope version 1, while changing the wire
format requires a new version. Profile facts are never duplicated in the
request or guessed from ambient state.

Sealed input continues past the request with the bound support section -- the
ordered files of [`compiler/support/support.gamma.sources`](compiler/support/support.gamma.sources)
under `GammaComposedV2` (`bootstrap/gamma/interpreter/COMPOSED_ARTIFACT.md`):
the byte-rope runtime, sealed-input support, and both `main` adapters authored
under `compiler/support/`. Both profiles accept the full four-member section;
ID 1 also accepts its original 2,998-byte three-member section, while ID 2
requires all four. The compiler checks every present member's length and
rolling byte sum before reading Delta source, then copies needed members
byte-for-byte into emitted Gamma.

`ConformanceBytesV1` caps sealed input and successful output at 4,194,304 bytes
and requires `main : Bytes -> Bytes`. Its adapter reads input, calls `main`,
preflights the returned value, and writes those exact bytes on success.
Exceeding input or output limits is a generated-program runtime status, not a
Delta trap or compiler error, and stays separate from the Gamma evaluator's own
limits.

`ConstructionBytesV1` also requires `main : Bytes -> Bytes`, widening inclusive
limits for compiler-sized programs:

| DCREQ ID | Delta source | Emitted Gamma | Application input | Application output |
| --- | ---: | ---: | ---: | ---: |
| 1 | 4 MiB | 16,777,212 bytes | 4 MiB | 4 MiB |
| 2 | 64 MiB | 128 MiB | 256 MiB | 128 MiB |

The construction adapter checks input length before calling `main` and returned
rope length before writing, walking concatenation children in order, skipping
empty nodes, writing singletons directly, and copying sealed-input views in
order. Exceeding input or output limits exits 253 or 254 with empty stdout.
Gamma host limits still apply: in the Gamma interpreter, the 4-byte length,
Gamma source, and sealed input share its 137,363,456-byte request buffer (so a
max-size construction receipt leaves 3,145,724 bytes for application input).
Compiling to native code or Alpha tape applies the backend's own image limits.

Older compiler builds retired the former `EpsilonCompilerV1` use of ID 2; the
current ID 2 accepts ordinary Delta byte programs only.

### Conformance observation profile

`ConformanceBytesV1` writes nothing until the returned `Bytes` passes
descriptor, length, traversal, and output-size preflight. Status 0 writes that
value; every failure writes empty stdout:

```text
132  Alpha VM illegal-instruction trap
248  InternalFailure
249  AuthoredTrap
250  StackExhausted
251  MemoryContainmentViolation
252  HeapExhausted
253  InputExtent
254  OutputExtent
255  unassigned and noncanonical
```

Status 132 is an Alpha VM illegal instruction, not a Delta trap. Status 249 is
one of Delta's closed authored traps. Status 255 stays unassigned so `-1`
projections cannot impersonate an internal failure. Divergence produces no exit
status.

## Compiler boundary family

Canonical compiler boundaries share one rule set:

- exit status `0..3` means Complete, Reject, Incomplete, or InternalFailure;
- success stdout is the exact unwrapped output (Gamma source for Delta, or raw
  Alpha tape for an Omega `alpha_bootstrap` product);
- failure stdout is one 40-byte `0xFF`-prefixed frame whose tag matches the
  exit status;
- unknown, malformed, noncanonical, or mismatched frames reject.

Delta uses `DCOUT` V1 (`[FF 44 43 4F 55 54 01 00]`) with coordinate spaces:

```text
0 none, 1 Delta source, 2 emitted payload, 3 internal row, 4 DCREQ,
5 bound support section
```

`DCREQ` checking runs before lexing, checking, profile validation, and
emission, in strict order: fixed header, magic/version/reserved bytes, profile
ID, declared source length, exact body bytes, bound support section, and exact
EOF. An oversized length therefore returns `Incomplete(source_bytes)` at byte
12 before reading body bytes. Unknown profile anchors at byte 8. Body
truncation or trailing bytes after the sealed input return `malformed_request`
at the first missing or trailing byte.

Support-section coordinates are absolute sealed-input offsets.
`incomplete_support_section` (code 1) anchors at observed EOF;
`member_mismatch` (code 2) anchors at the corrupt member's offset. Both return
a single `Reject` frame with no partial output. Materialization scripts check
each length and the packed support digest before assembling sealed input.

After static checking passes, missing `main` reports coordinate 0 and a wrong
`main : Bytes -> Bytes` signature anchors at the `main` declaration name.

The compiler embeds all diagnostic tables directly; no external host table acts
as a runtime input. Generated-program statuses 248-254 are runtime outcomes,
never compiler DCOUT frames.

## Compilation requirements

The Gamma-authored Delta compiler must type-check before emitting, erase types
into a defined runtime layout, and output canonical Gamma source for the
Beta-authored Gamma evaluator (Beta alone encodes Alpha). Emitted Gamma must
support arbitrary arity and proper tail calls. The compiler must not call an
external evaluator, extend Gamma or Alpha with Delta ops, interleave Alpha
emission with checking, or turn private limits into Delta semantics.

The staged compiler implements arbitrary-field finite ADTs (including recursive
data), exhaustive matches, exact call signatures, lexical local scoping,
checked signed arithmetic, tail-call preservation through `if`/`let`/`match`,
and the five `Bytes` operations over a length-bearing rope.
`ConformanceBytesV1` framing, schema checking, and execution work end to end.
DCOUT covers request errors, source-byte and lexical errors, integer range,
syntax, duplicate globals, local/pattern conflicts (codes 9-10), unknown names
and types (11-14), type/arity mismatches (15-16), duplicate/nonexhaustive
matches (17-18), missing `main` (19), and entry schema mismatch (20).

Before declaration resolution, the global census enforces:

- **Functions (code 4):** 32,768 fresh authored functions (duplicate check
  before limit; 32,769th returns `Incomplete` at its name). Generated helpers
  and metadata copies do not count. For profile 1, emitted Gamma fits Gamma's
  2,097,152-row table via the 8-byte-per-declaration payload bound; the
  [generated-census gate](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/generated-function-census/README.md)
  executes a 32,768-function receipt with runtime helpers.
- **Constructors (code 3):** 65,536 fresh constructors globally across all data
  declarations (duplicate check before limit; 65,537th returns `Incomplete` at
  its name before metadata allocation; duplicate types reject first).
- **Types (code 2):** 65,536 total types including `Int` and `Bytes` (65,534
  nominal declarations; duplicate check before limit; 65,537th returns
  `Incomplete` at its name before constructor processing).
- **Active locals (code 5):** 65,536 simultaneously active bindings per
  function across parameters, `let`s, and pattern binders (conflict/annotation
  checks run in their phase order before limit; 65,537th returns `Incomplete`
  at its name; saved scopes restore counts so siblings do not accumulate).

Declarations, constructors, and fields resolve in authored order (parameter
conflicts before annotations, parameters before result, all declarations before
bodies). Lowering builds a complete expanded Gamma plan with explicit
continuations, binding IDs, and expression-list heights before writing output.
Normalization reuses fitting subtrees and extracts over-height fragments into
helpers under Gamma's 255-list body limit, sharing original binding atoms
between helper parameters and call arguments while preserving evaluation and
tail positions. Serialization prints that plan using exact source spans for
names and literals.

Count-only preflight sums cached node extents plus support members, separators,
and the final LF using checked addition. Exceeding the profile payload cap
returns `Incomplete` code 12 in space 2 at that cap with the exact requested
count before writing any byte. Negative retained counts return
`InternalFailure` code 2 (`emission_metadata_contradiction`) at internal row 0
(the program record). Positive private-metadata overflow and late replay
mismatches stay raw evaluator failures. The
[selected producer's occurrence bound](compiler/implementation/emission/README.md#reachable-byte-count-bound)
keeps profile-1 counts below `2^62`; profile 2 lies outside that proof, though
addition remains checked.

Grammar enforces the 1,024-level expression `parse_depth` limit (code 8):
function bodies start at 1, expression children and match-arm bodies add 1,
and declarations/parameters/patterns add 0; level 1,025 returns `Incomplete`
code 8 at that node's start after balanced parsing completes. Parsing and
grammar also share the cumulative syntax-arena budget (code 7): 114,294,752
bytes in profile 1 and 4,294,967,296 bytes in ConstructionBytesV1, charging 40
bytes per Gamma pair (leaving 32 tail bytes in profile 1 and 16 in profile 2)
before each allocation group and anchoring at the owning construct or EOF.

In profile 1, every emitted receipt is at most 16,777,212 bytes (inside Gamma's
137,363,456-byte request buffer) and holds at most 2,097,151 declarations (at
least 8 bytes each: `(`, `def`, `Int`, `)`), fitting Gamma's 2,097,152-row
table; profile 2 relies on Gamma admission directly. Normalization keeps every
generated body within 255 lists and 68,608 static bindings (inside Gamma's
131,072-row validation environment). Runtime stacks, heap, and output of
generated programs remain those programs' own limits, never compiler DCOUT
frames. The compiler's own storage and profile-1 pair containment are proved in
the [execution-storage audit](compiler/implementation/boundary/execution_storage.md#cumulative-pair-containment)
(at most 3,092,641,319 pairs inside the 3,422,447,206-pair arena, 90.36%,
329,805,887 pairs headroom); profile 2 stays outside that Beta-evaluator pair
bound. Evaluator failures are never substituted for compiler DCOUT frames. The
old concatenative-Gamma compiler is retired; these checks do not by themselves
close the full Delta bootstrap edge.
