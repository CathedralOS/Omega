# Gamma evaluator profile

## Request

The evaluator consumes one exact byte stream:

```text
0..4   little-endian u32 Gamma source length
4..    exact Gamma source bytes
...    all remaining bytes as sealed input
```

The complete request is capped at 137,363,456 bytes (the selected 131 MiB
evaluator frame). Source accepts HT, LF, CR, and printable ASCII only.

## Observation

Every `write` is buffered inside the evaluator. A scalar `main` preserves the
Gamma transformer convention: its value must be `0..255`, is appended to the
buffer, the complete buffer is published, and status zero is returned.

An application source begins with the exact first declaration
`(def $application () Int 1)` and returns `(pair status publish)` from `main`.
The validated marker selects application failure ownership before execution.
Both result fields must be scalar, `status` must be `0..254`, and `publish` must
be zero or one. Status zero requires publication. A nonzero published result
requires a nonempty buffer, making publication reconstructible from the process
observation. A discarded result must have nonzero status. The evaluator
validates the complete result before either flushing or discarding the buffer.

Before a valid application result is returned, evaluator-owned statuses are:

| Status | Meaning |
| ---: | --- |
| 0 | Complete scalar transformer. |
| 1 | Invalid request or Gamma source. |
| 2 | Authored trap while evaluating reached code. |
| 3 | Incomplete bounded storage. |
| 4 | Internal evaluator contradiction. |

Evaluator failures expose no stdout. A valid application result selects its own
declared status. Status-zero stdout, including empty stdout, and nonempty
nonzero stdout are authoritative publication; empty nonzero stdout is a
discarded outcome. Invocation plumbing applies only that generic predicate and
does not decode application statuses or bytes.

After a validated application marker, evaluator failures map to the generic
generated-program block: internal or unclassified evaluator failure is 248,
authored trap is 249, value/environment/call-stack exhaustion is 250, immutable
pair exhaustion is 252, request extent is 253, and buffered-output extent is
254. Status 251 is reserved for a detected memory-containment violation; no
checked evaluator path currently produces it. Invalid Gamma source remains
status 1 before application execution.

## Private partition

The current evaluator uses these Alpha memory regions:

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

The retired `0x00100000..0x01100000` request and `0x0e000000..0x0efffffc`
output regions are unused. The selected AlphaBootstrapV5 realization provides
128 GiB of memory. The Alpha
tape occupies low memory and the hidden Alpha call stack still grows down
from `0x10000000` — the same address the request region starts at; the stack
uses only the bytes strictly below its origin, so request writes can never
meet it. Pairs grow upward from `0x20400000`, above the output buffer. The
function partition occupies part of the former pair region. The environment
uses the space between the former request end and the value stack, including
the former function partition at `0x01200000..0x01300000`. Every evaluator-owned
extent is preflighted before use; the hidden Alpha stack is discharged by the
containment argument below.

## Exact capacities

All counts below belong to this evaluator profile, not to Gamma's language
semantics. An operation that would exceed one of them halts with status 3
before the offending store or write. Equality with an end address is admitted;
only an extent beyond the end is refused.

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

The request maximum includes its four-byte length. Consequently a source with
no sealed input is at most 137,363,452 bytes. An exact-size request receives one
EOF probe and proceeds; one additional byte selects status 3 before framing.
A declared source extent outside the retained request is malformed framing and
selects status 1 instead.

Function and environment insertion preflight the next count before deriving a
row address. The value stack preflights the complete 16-byte next entry. Pair
allocation preflights the complete 40-byte node; its arena has 16 unusable tail
bytes after the maximum whole-node count. Output preflights each buffered byte.
A scalar transformer may emit at most 135,266,303 bytes with `write` before its
final byte. An application result may publish all 135,266,304 buffered bytes.

The 2,097,152 five-word function rows occupy `0x04000000..0x09000000` in
authored declaration order. A separate sorted index of 2,097,152 eight-byte row
pointers occupies `0x09000000..0x0a000000`, inside the same function partition.
Lookup compares name length and then exact name bytes by binary search; it
does not change declaration order, the retained `main` row, or first-declaration
application-marker ownership. Census checks duplicates before the selected
function-count preflight. After admitting and completing a row, insertion
shifts only initialized index entries and stores its pointer at an index no
greater than 2,097,151. Lookup reads only the initialized prefix. The last
physical row's last word starts at `0x08fffff8`; the last index slot starts at
`0x09fffff8`. Both writes end exactly at their respective region boundaries.
The region uses previously unused Alpha memory and remains below the hidden
stack's exclusive upper bound; pair storage, buffered output, and request
bytes sit entirely above the stack origin and do not change containment.

Under the V4 request bound, exhaustion of this table was unreachable. At the
V5 frame a source can hold more than 2,097,152 declarations: census still
consumes at least eight distinct bytes per completed row (the declaration's
parenthesis, `def`, `Int`, and close), so a request larger than
`8 * 2,097,152 = 16,777,216` source bytes could exceed the physical table.
The count preflight is now the live controlling boundary and refuses the
next row before its store, selecting status 3. Exercising it requires a
request of more than 16 MiB of declarations; sorted-index insertion's
quadratic pointer movement then dominates the run, so this boundary is
discharged by the preflight argument rather than an executable adjacent
case.
This admits generated helpers beyond the former 65,536-function ceiling without
an AST, another compiler pass, or a separate generated-function refusal.
Sorted-index insertion still has quadratic worst-case pointer movement for
reverse-ordered names; the enlarged capacity does not remove that cost.

Environment row 131,071 starts at `0x014fffe0`; its final word starts at
`0x014ffff8` and ends exactly at the value-stack boundary. Request insertion
occupies `0x10000000..0x18300000` — above the hidden stack's exclusive bound —
including its non-storing EOF probe, and cannot reach this region. The additional
rows use previously unused memory without increasing Alpha RAM or moving any
other live region. Static validation resets this environment for every function
and visits unreachable bodies; runtime non-tail calls retain caller rows,
whereas tail calls replace the current activation.

The [Delta generated-environment control](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/resource-boundary/README.md#generated-validation-environments)
requires this headroom: 65,534 authored parameters plus three checked-arithmetic
bindings exceeded the former 65,536-row provision even though Delta admitted
the source. This fixes that measured admission gap, not all generated-Gamma
admission or runtime exhaustion. Environment name lookup remains linear.

The 256-context cap is stronger than the physical function-frame arena: `main`
owns one frame and each live non-tail context can own one more, so at most 257
frames are reachable. Proper-tail calls release their temporary context and
reuse the current frame. The physical frame-end check remains defensive and
also selects status 3, but cannot be the first exhausted resource under this
profile.

## Containment argument

Declaration census bounds every expression body to 255 nested lists before
validation or evaluation. Validation recurses only over that bounded syntax;
it does not enter called bodies. During evaluation, ordinary call depth is
bounded by the 256 live contexts, while tail `if`, tail `let`, and tail calls
loop or reuse the current activation.

Grouped `let` validation and execution loop over binding rows. They retain one
saved outer scope and only the current initializer's name coordinates; completed
initializers do not accumulate temporary-value entries or native return addresses.
Each binding still occupies its ordinary lexical row. A group's initializer has
three authored enclosing lists (the `let`, binding list, and binding row), while
its final expression has one. Census measures these actual lists. The binding
helper adds one pending native call while evaluating an initializer; reserve two
additional return addresses per expression level in the bound below.

Function-index search, comparison, and insertion use bounded loops, not
recursive calls. The evaluator's Alpha call graph has no other recursive cycle.
A conservative bound of 18 live Alpha return addresses per expression level
per active Gamma frame, plus 512 fixed helper slots, is
`18 * 256 * 257 + 512 = 1,184,768` return addresses, or 9,478,144 bytes. The
highest lower-memory allocation ends at the context rows' `0x02000000`,
leaving 96 MiB between the deepest live return address and the stack origin —
the stack's first store lands at `0x0ffffff8`, strictly below the request base
`0x10000000`, so upper regions cannot alias the hidden stack either.
The pair arena starts at `0x20400000` and grows upward, while
every live return address is strictly below it. Its complete-node preflight
keeps all pair stores below Alpha's `0x2000000000` memory end. Pair projection
requires the retained pair kind, an allocated aligned node in this same upper
arena, and its marker; integer values do not acquire pointer provenance by
matching a relocated address.

Every other memory access is based on one of the preflighted extents above, a
source/input span within the retained request, a fixed table inside the tape,
or a fixed-size row selected by an already bounded count. Runtime `/` and `%`
precheck zero and `INT64_MIN / -1`, translating both Alpha arithmetic traps to
status 2. Thus no admitted evaluator execution reaches an Alpha bounds trap or
exposes an Alpha arithmetic trap as a Gamma outcome. Gamma has no time or work
bound; a nonterminating program diverges.

The selected implementation is
[`gamma_evaluator.beta`](gamma_evaluator.beta), a 1,662-line,
48,303-byte addressed Beta program assembling to an 8,447-byte Alpha tape. Its
current SHA-256 identities are:

```text
Beta source  a588fd718cd1f86a97f55e2f83368b80c5063f233296b091ec7c1561c768a5a6
Alpha tape   b2d35f99f8886985306dba1c5bc5309fb2c389b1c80b1fe79b79ed69f7042a0a
```

The tokenizer and expression parser share one character reader. It packs one
to eight decoded bytes into one little-endian integer. A printable ASCII
byte, `\n` or `\s` contributes one byte. Function,
parameter and let names must be symbols. These checks also run inside unused
functions before the program executes.

The list-head classifier reads at most eight bytes from the token and compares
the packed word with the 15 intrinsic spellings in class order. Gamma rejects
NUL throughout the source before tokenization, so zero padding preserves exact
spelling and length. Longer heads go directly to function lookup.

Proper-tail execution, static validation of unreachable bodies, exact resource
outcomes, bounded output, profile-owned arithmetic traps, and provenance-tagged
immutable-pair allocation are implemented. Buffered scalar transformation and
generic application publication share this one selected evaluator. The gate
pins exact source and tape identities, former function ceilings and the
controlling exact/adjacent request extent, plus exact/adjacent environment,
syntax-depth, and call-context boundaries; the fixed identity makes the remaining
arithmetic extent arguments above reviewable against one immutable subject
rather than a host model.

The separate [heap-boundary gate](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/heap-boundary/README.md)
executes ordinary Gamma allocation loops past the entire retired V4 arena
under scalar and application publication; the 3.4-billion-node exact boundary
is no longer executable in gate time. It also crosses the
previous 20,132,659-pair ceiling. This profile increase is driven by the actual
complete-D parser customer: the prior evaluator exhausted its immutable heap
with raw application status 252 before publishing the twelve-invocation result.
It does not change Gamma meaning, allocate an unbounded heap, or convert an
outer evaluator failure into an Epsilon observation.

## Nested-call boundary and the Delta checker

`BOOTSTRAP-AUTHORING-READABILITY` asked whether the Gamma-written Delta
checker's hand-built continuation frames should be replaced by direct
recursion. The measured boundary of this profile decides it: a non-tail
`descend` recursion completes at 256 live contexts and is refused at 257
(status 3, or the generic application status 250), while a proper-tail
control completes 4,096 levels in constant space. Solving the containment
inequality above for a raised cap gives `18 * 256 * (N+1) + 512 <=
2,097,152`, so at most 454 contexts fit the hidden-stack margin — below the
Delta customer's admitted expression depth of 1,024. No context-cap
increase under this memory map serves the customer. (Under AlphaBootstrapV5
the same inequality over the new 96 MiB stack margin admits about 2,728
contexts — the arithmetic changed, the priced decision below stands.)

The two enabling routes were priced without restructuring the customer.
Under the former map, region rebalance (moving buffered output out of the
stack margin) would have admitted about 2,274 contexts, but required a
rebuilt evaluator tape, re-pinned
identity records in this profile, `tools/bootstrap/gamma/evaluator_env.sh`,
`tests/bootstrap/proofs/heap-boundary/evaluator.tsv`, and
`bootstrap/delta/compiler/delta_compiler.composed`, re-derived exact/adjacent
context and environment controls, a new subject for the Beta-encoding
proof, and a permanent coupling of Delta's `parse_depth` to this profile's
context cap — an over-depth Delta program would then surface as raw status
250 rather than a compiler-owned refusal. Evaluator-owned continuation
records remove the bound entirely at the largest audit burden of the
three and are dominated for this customer.

The stack comparison is therefore decided on priced costs: the
source-level explicit continuation frames in the Delta checker are
retained. They are already built, audited, and passing the complete
Epsilon closure, and every enabling route must be paid in full before a
direct-recursion rewrite could even be measured. A source-only
direct-recursion rewrite of `checking/types/branches.gamma` was already
attempted and fails at depth 256 under this profile; do not repeat it.

## Expression scanning

Retain structural scanning for the
[complete-D customer](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/omega-parser/README.md#gamma-scanning-review).
`skip_expression` has four call sites: declaration census, false tail `if`,
and the two ordinary `if` paths. Census establishes the syntax-depth bound;
ordinary evaluation must leave the cursor after the complete expression.
A true tail `if` already avoids scanning its unused alternative because
activation return restores the caller's cursor. These scans cannot simply be
deleted without replacing those obligations.

An expression-end index could eliminate repeated skipping, but function rows
alone do not describe nested expressions. A dense four-byte offset per possible
request byte would require 64 MiB; a sparse representation would need its own
lookup and capacity argument. Either adds initialized-entry, matching-close,
source-span, and partition-containment obligations, plus changed source/tape
pins and reconstruction and failure controls. It need not change the Alpha
seed or add a proof rule, but encoding equality would still not prove Gamma
semantics. No measured customer failure currently warrants those additions.

The punctuation helpers now compare the token's first byte directly. The
existing tokenizer isolates parentheses as singleton tokens and gives character
literals an apostrophe prefix, so this preserves the full token test without a
second lexer or index. Both 30-byte helper slots and every control address stay
fixed; only 36 tape bytes change. That punctuation change left the ordinary name
and keyword comparisons in place.

The punctuation calls have a nonempty source token: `need_token` rejects EOF,
and the census checks `next_token`'s success before calling either helper.
The classification entry is the sole unchecked `next_token` call: census has
already required a nullary `main` and validation has succeeded before it resets
the cursor to the start of that nonempty source. Its first token is therefore
the already-censused opening parenthesis. EOF leaves old token registers in
place, but no punctuation call uses them after EOF. Prefix controls check that
sealed parentheses or the exact missing suffix cannot complete truncated
ordinary/application sources, including character literals and grouped lets.

On Linux x86-64, the complete Delta-to-Epsilon diagnostic receipt reconstructed
byte-identically: the prior evaluator used 349.620 CPU / 354.968 wall seconds;
the direct punctuation version used 335.574 CPU / 339.061 wall seconds. These
are single observations (about 4% less CPU), not a portable speed guarantee.
A 10,000-call microbenchmark improved by about 29%, which is not representative
of the complete receipt. The full Gamma fixture matrix, including grouped lets,
name lookup, environment and depth boundaries, rejection, and augmentation,
also passed. The 33,330-byte source-authored Gamma compiler
(SHA-256 `7b439ef26f2cb8a27bb9c0a2b4d5bfca6e7efeed0a5bdf9d798c04b65370b946`)
constructed the same 457,252-byte compiler tape
(`71f6650f8201294e6654217f38fcd431fd8daaa233e0330c5da29e9819ad7e71`):
47.263 seconds versus 62.362 seconds on the prior evaluator, again single
observations. No expression-end index or new storage partition was introduced.

Historical full-subject proof measurements remain bound to the exact source
and tape at `d19361fe4deae73e1b488a940a872fec1ed885cb`; their old hashes and
certificate figures were not transferred to this evaluator. That optional
research is not a prerequisite for source construction.
