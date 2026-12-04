# Gamma evaluator profile

## Request

The evaluator reads one exact byte stream:

```text
0..4   little-endian u32 Gamma source length
4..    exact Gamma source bytes
...    all remaining bytes as sealed input
```

A complete request is capped at 137,363,456 bytes (the 131 MiB evaluator frame).
Source accepts only HT, LF, CR, and printable ASCII.

## Observation

Every `write` appends to an internal output buffer. A scalar `main` follows the
Gamma transformer convention: its result must lie in `0..255`, is appended to
the buffer, the full buffer is written to stdout, and the process exits with
status 0.

An application program starts with `(def $application () Int 1)` as its first
declaration and returns `(pair status publish)` from `main`. That marker enables
application exit codes before execution begins. Both fields must be scalars,
`status` must be in `0..254`, and `publish` must be 0 or 1. Status 0 requires
publication. A nonzero published result requires a nonempty buffer so the caller
can distinguish publication from discard using stdout alone. A discarded result
must have nonzero status. The evaluator checks both fields before flushing or
discarding the buffer.

Before an application returns a valid result, the evaluator uses these exit
codes:

| Status | Meaning |
| ---: | --- |
| 0 | Complete scalar transformer. |
| 1 | Invalid request or Gamma source. |
| 2 | Program trap during execution. |
| 3 | Exhausted evaluator memory or stack limit. |
| 4 | Internal evaluator bug. |

Evaluator failures emit no stdout. A valid application result exits with its
returned status. Status-0 stdout (including empty stdout) and nonempty nonzero
stdout count as published output; empty nonzero stdout is a discarded result.
Launcher scripts check only that rule and never parse application statuses or
output bytes.

Once the application marker is validated, evaluator failures map to the
generated-program status block: 248 for internal or unclassified failure, 249
for a program trap, 250 for value/environment/call-stack exhaustion, 252 for
immutable-pair exhaustion, 253 for request size overflow, and 254 for output
buffer overflow. Status 251 is reserved for memory-containment violations; no
checked path currently triggers it. Invalid Gamma source still returns status 1
before application execution starts.

## Private partition

The evaluator partitions Alpha memory as follows:

```text
0x01100000..0x01500000   lexical environment rows
0x01500000..0x01d00000   temporary value stack
0x01e00000..0x01f00000   function activation rows
0x01f00000..0x02000000   nested-call context rows
0x04000000..0x0a000000   function rows and lookup index
0x10000000..0x18300000   request bytes
0x18300000..0x20400000   buffered output bytes
0x20400000..0x2000000000 immutable pair nodes
```

The old `0x00100000..0x01100000` request region and `0x0e000000..0x0efffffc`
output region are unused. AlphaBootstrapV5 supplies 128 GiB of memory. The Alpha
tape sits in low memory and the Alpha call stack grows downward from
`0x10000000` (the start of the request buffer); because the stack only touches
bytes strictly below `0x10000000`, it never collides with request writes. Pairs
grow upward from `0x20400000` above the output buffer. Functions occupy part of
the old pair region. The environment fills the space between the old request end
and the value stack, including the former function table at
`0x01200000..0x01300000`. The evaluator bounds-checks every region before
writing; the containment argument below bounds the Alpha call stack.

## Exact capacities

These limits belong to this evaluator profile, not to Gamma's language spec.
Exceeding any limit halts with status 3 before the offending write. Matching an
end address exactly is allowed; going past it fails.

| Resource | Retained representation | Maximum |
| --- | --- | ---: |
| complete request | bytes at `0x10000000` | 137,363,456 bytes |
| function census | five-word rows; physical capacity is now reachable within a framed request | 2,097,152 rows |
| active lexical environment | four-word `(name span, value, kind)` rows | 131,072 bindings |
| temporary values and arguments | two-word `(value, kind)` entries | 524,288 values |
| nested expression lists | evaluator recursion, prechecked during census | 255 lists |
| nested call contexts | three-word rows, slot zero reserved | 256 contexts |
| active function frames | six-word rows | 257 reachable frames |
| immutable pairs | five-word `(marker, left, left kind, right, right kind)` nodes | 3,422,447,206 pairs |
| buffered output | bytes published after result validation | 135,266,304 bytes |

The request limit includes the four-byte length header, so a source with empty
stdin can be at most 137,363,452 bytes. An exact-size request performs one EOF
check and succeeds; one extra byte exits with status 3 before parsing. A
declared source length past the actual request size is a framing error and exits
with status 1.

Function and environment insertions check the next count before computing a row
address. The value stack checks the full 16-byte entry before pushing. Pair
allocation checks the full 40-byte node; 16 tail bytes remain unused after the
maximum whole-node count. Output checks each buffered byte. A scalar transformer
can emit up to 135,266,303 bytes via `write` before its return byte; an
application can flush all 135,266,304 buffered bytes.

The 2,097,152 five-word function rows live at `0x04000000..0x09000000` in
declaration order. A sorted index of 2,097,152 eight-byte row pointers lives at
`0x09000000..0x0a000000`. Lookup binary-searches by name length and then exact
bytes without altering declaration order, the `main` entry, or first-declaration
application detection. Census rejects duplicates before checking the function
count limit. After storing a row, insertion shifts only initialized index slots
and writes at index `<= 2,097,151`. Lookup reads only the initialized prefix.
The last row's final word starts at `0x08fffff8` and the last index slot starts
at `0x09fffff8`, ending right on their region boundaries. This partition uses
formerly unused memory below the Alpha stack, while pairs, output, and requests
remain above the stack origin.

Under the V4 request cap, this function table could not fill up. Under the V5
frame, a source can exceed 2,097,152 declarations: each declaration takes at
least 8 bytes (`(`, `def`, `Int`, `)`, etc.), so sources above
`8 * 2,097,152 = 16,777,216` bytes can hit the table cap. The count check stops
the next row before writing and exits with status 3. Testing that boundary
directly takes over 16 MiB of declarations and hits quadratic insertion shifts,
so the check is verified by inspection rather than an executable test. Raising
the ceiling past 65,536 functions allows generated helpers without adding an AST
or another compiler pass. Sorted-index insertion stays quadratic for
reverse-sorted names.

Environment row 131,071 starts at `0x014fffe0` and its final word starts at
`0x014ffff8`, ending right at the value stack. Request reads stay in
`0x10000000..0x18300000` above the Alpha stack (including the EOF probe) and
cannot touch this region. Adding environment rows uses unused memory without
growing Alpha RAM or shifting other regions. Validation clears the environment
between functions and still checks unreachable bodies; at runtime, non-tail
calls keep caller bindings while tail calls reuse the current frame.

The [Delta generated-environment control](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/resource-boundary/README.md#generated-validation-environments)
motivated this increase: 65,534 parameters plus three checked-arithmetic
bindings exceeded the old 65,536-row limit even though Delta accepted the
source. This closes that gap without ruling out other generated-Gamma limits.
Environment lookup remains linear.

The 256-context cap is tighter than the physical activation-frame region: `main`
takes one frame and each active non-tail context adds one, capping reachable
frames at 257. Proper tail calls release their temporary context and reuse the
current frame. The physical frame-end check remains as a status-3 safeguard but
cannot trigger first.

## Containment argument

Census limits every expression body to 255 nested lists before validation or
execution. Validation recurses only over that bounded syntax without entering
callees. Execution limits non-tail call depth to 256 live contexts, while tail
`if`, tail `let`, and tail calls loop or reuse the current frame.

Grouped `let` validation and evaluation loop over bindings, saving only the
outer scope and current initializer name span; finished initializers do not pile
up value-stack entries or return addresses. Each binding still uses one
environment row. A group initializer sits inside three lists (`let`, binding
list, binding row) while the body expression sits inside one; census counts
these actual lists. Evaluating an initializer adds one native call, so we
reserve two extra return addresses per expression level below.

Function-index search, comparison, and insertion are loops, not recursion, and
the evaluator has no other recursive cycles. Allowing a conservative 18 Alpha
return addresses per expression level per active Gamma frame plus 512 helper
slots gives `18 * 256 * 257 + 512 = 1,184,768` return addresses (9,478,144
bytes). Lower memory ends at `0x02000000` (the context rows), leaving 96 MiB
below the stack origin. The first stack store lands at `0x0ffffff8`, strictly
below the request buffer at `0x10000000`, so upper regions never overlap the
stack. The pair arena starts at `0x20400000` and grows upward above every stack
slot, with complete-node checks keeping all writes below Alpha's `0x2000000000`
end. Pair projection checks the pair kind tag, aligned address inside the pair
arena, and marker word, so arbitrary integers cannot forge pair pointers.

Every other memory access uses a checked region bound, a source/input span
inside the request, a fixed table in the tape, or a row indexed by a bounded
count. Runtime `/` and `%` pre-check zero divisors and `INT64_MIN / -1`,
converting both Alpha traps to status 2. No valid run can hit an Alpha bounds
trap or leak an Alpha arithmetic trap. Gamma has no step limit; nonterminating
programs diverge.

The evaluator implementation is [`gamma_evaluator.beta`](gamma_evaluator.beta)
(1,662 lines, 48,303 bytes), assembling to an 8,447-byte Alpha tape:

```text
Beta source  a588fd718cd1f86a97f55e2f83368b80c5063f233296b091ec7c1561c768a5a6
Alpha tape   b2d35f99f8886985306dba1c5bc5309fb2c389b1c80b1fe79b79ed69f7042a0a
```

The tokenizer and parser share one character reader that packs 1 to 8 decoded
bytes into a little-endian integer. Printable ASCII, `\n`, and `\s` each add one
byte. Function, parameter, and `let` names must be symbols; these checks run on
unused functions before execution too.

The list-head classifier reads up to 8 bytes from the token and compares that
packed word against the 15 built-in names in order. Because Gamma rejects NUL
bytes before tokenization, zero padding preserves exact spelling and length.
Longer names go straight to function lookup.

This evaluator implements proper tail calls, static checking of unreachable
bodies, exact resource exit codes, buffered output, checked arithmetic traps,
and tagged immutable pairs for both scalar transformers and applications. Tests
pin exact source and tape hashes, old function ceilings, and exact/off-by-one
request, environment, syntax-depth, and call-context limits; pinning one fixed
binary lets reviewers audit the remaining arithmetic bounds directly.

The [heap-boundary gate](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/heap-boundary/README.md)
runs Gamma allocation loops past the entire retired V4 arena (and past the
earlier 20,132,659-pair cap) under both scalar and application modes; reaching
the full 3.4-billion-node limit takes too long for normal tests. The complete-D
parser drove this capacity increase after exhausting the old pair heap with
status 252 before finishing its twelve-invocation run. Enlarging the arena does
not change Gamma semantics, make memory unbounded, or turn evaluator failures
into Epsilon results.

## Nested-call boundary and the Delta checker

`BOOTSTRAP-AUTHORING-READABILITY` asked whether we could replace the
Gamma-written Delta checker's explicit continuation frames with direct
recursion. This profile's limits answer no: non-tail `descend` succeeds at 256
live contexts and fails at 257 (status 3, or status 250 for applications), while
tail calls run 4,096 levels in constant space. Under the old memory map,
`18 * 256 * (N+1) + 512 <= 2,097,152` capped the stack margin at 454 contexts—well
below Delta's 1,024-level expression depth. (Under AlphaBootstrapV5's 96 MiB
stack margin, the inequality allows about 2,728 contexts, but the cost decision
below still stands.)

We priced two ways to enable direct recursion without changing the Delta
checker. Moving buffered output out of the stack margin under the old map would
have allowed ~2,274 contexts, but required rebuilding the evaluator tape,
updating hashes across this doc, `tools/bootstrap/gamma/evaluator_env.sh`,
`tests/bootstrap/proofs/heap-boundary/evaluator.tsv`, and
`bootstrap/delta/compiler/delta_compiler.composed`, re-verifying context and
environment bounds, re-proving the Beta encoding, and coupling Delta's
`parse_depth` to the evaluator's context cap (turning over-depth Delta programs
into raw status 250 instead of a compiler diagnostic). Heap-allocated
continuation frames inside the evaluator remove the cap entirely but add even
more audit cost.

We therefore keep explicit continuation frames in the Delta checker. They are
already built, audited, and passing on the full Epsilon closure, whereas any
enabling route costs full rework upfront before direct recursion can even be
tested. A direct-recursion rewrite of `checking/types/branches.gamma` was
already tried and failed at depth 256; do not retry it.

## Expression scanning

Keep structural scanning for the
[complete-D customer](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/omega-parser/README.md#gamma-scanning-review).
`skip_expression` has four callers: census, false tail `if`, and both branches
of non-tail `if`. Census enforces the nesting-depth limit, and non-tail
evaluation must advance the cursor past the whole expression. True tail `if`
already skips scanning its dead branch because returning restores the caller's
cursor. Deleting these scans would drop those guarantees.

An expression-end index would avoid rescanning, but function rows alone do not
cover nested expressions. A dense 4-byte table per request byte would cost 64
MiB; a sparse table needs its own lookup and bounds proof. Either adds
initialization, brace-matching, span, and partition checks plus new source/tape
hashes and tests—and encoding proofs still would not prove Gamma semantics. No
current bottleneck justifies that complexity.

The punctuation helpers now check only the token's first byte. Because the
tokenizer already emits single-character tokens for parentheses and prefixes
character literals with `'`, this keeps identical behavior with no extra lexer
or index. Both 30-byte helper slots and all branch targets stay fixed; only 36
tape bytes changed, and name/keyword comparisons stayed unchanged.

Every punctuation call operates on a nonempty token: `need_token` rejects EOF,
and census checks `next_token` before calling either helper. The classifier's
single unchecked `next_token` runs only after census has required a nullary
`main` and validation has passed, so resetting to byte 0 guarantees the opening
`(` is present. EOF leaves old token registers intact, but no punctuation helper
reads them after EOF. Truncation tests confirm that sealed parentheses or
missing suffixes cannot complete cut-off scalar or application programs,
including character literals and grouped lets.

On Linux x86-64, the Delta-to-Epsilon diagnostic receipt rebuilt
byte-identically: 335.574 CPU / 339.061 wall seconds with direct punctuation
versus 349.620 CPU / 354.968 wall seconds before (~4% less CPU, single run, not
a portable guarantee). A 10,000-call microbenchmark sped up by ~29% (not
representative of full builds). All Gamma tests passed, and the 33,330-byte
Gamma compiler (`7b439ef26f2cb8a27bb9c0a2b4d5bfca6e7efeed0a5bdf9d798c04b65370b946`)
built the identical 457,252-byte tape
(`71f6650f8201294e6654217f38fcd431fd8daaa233e0330c5da29e9819ad7e71`) in 47.263 s
versus 62.362 s previously (single runs). No expression-end index or memory
partition was added.

Older proof measurements apply only to the exact source and tape at
`d19361fe4deae73e1b488a940a872fec1ed885cb`; their hashes and certificate counts
do not carry over to this evaluator, and that optional research does not block
source builds.
