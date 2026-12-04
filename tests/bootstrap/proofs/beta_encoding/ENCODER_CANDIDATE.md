# Paused complete encoder candidate

This temporary note records one concrete integration design for the
[complete encoding subject](ACCEPTANCE.md). It is not current Beta semantics, a
proven resource fit, or authorization for isolated helper work. Delete it once
an integrated source-owned encoder or a better-evaluated design replaces it while
keeping the research proof goal. It sits outside the bootstrap construction MVP;
implementation status lives on the bootstrap board.

## Proposed computation

One total encoder entry runs raw-source envelope and capacity admission,
token-by-token scanning, an EOF flush requiring no pending operands, and
output-fragment flattening. The checker verifies explicit equalities rather than
running the encoder. Root reconstruction fixes the raw source, tape, limits, and
theory independently of proof production.

Represent raw source as a mechanical byte tree
`Empty | Leaf(Byte) | Join(Source, Source)`, never split on token or instruction
boundaries. Recursion consumes an unchanged immediate child. Incoming state
holds comment mode, reversed pending token, operand expectation, checked output
count, and sticky failure — without a completed-token list or output history.

Valid tokens are at most 19 bytes including an assertion colon. That is not a
malformed-token cap: without early rejection, pending tokens and reversals can
span the entire admitted source, so cost and memory bounds must cover that case
without inventing a token-length language error.

Each scan step returns an updated state and a fragment
`Empty | Chunk(ByteList) | Join(Fragment, Fragment)`. One token emits at most
eight bytes; source joins combine fragments in source order while threading only
state, with no empty-join simplifier needed. On success:

```text
flatten(Empty, tail) = tail
flatten(Chunk(bytes), tail) = append(bytes, tail)
flatten(Join(left, right), tail) = flatten(left, flatten(right, tail))
```

Append recurses on the unchanged list tail, and flatten on unchanged fragment
children. Each output byte appends once rather than once per source ancestor,
though flattening, projection, congruence, and root-equality proofs still cost
work.

## Token transitions

Keep complete-token register and HEXWORD parsers with explicit reversal,
including leading zeroes, lowercase spelling, exact width, and full input
consumption, without adding a separate character-recognizer framework.

| Expectation | Token | Next |
| --- | --- | --- |
| R | Register | Ready |
| X | HEXWORD | Ready |
| RR | Register | R |
| RX | Register | X |
| RRX | Register | RX |

In Ready, all 21 mnemonics choose exact opcode and expectation and emit the
opcode immediately (including operand-free `ret`). `dw` enters X without an
opcode. Assertions are valid only in Ready, must equal the current output count,
and emit nothing. Unknown or misplaced tokens produce Invalid. Registers emit
one byte; words use the shared eight-byte little-endian serializer.

Because intermediate fragments are not final output, later wrong or missing
operands block Success without a whole-instruction buffer. Check nonwrapping
count growth and output capacity on every emission, keeping sticky exhaustion;
checking only at EOF could mask an earlier capacity error behind a later syntax
error. Separators flush tokens; semicolons flush and enter comment mode; CR and
LF end comments. EOF flushes once and requires Ready, even after comments. Full
envelope admission still checks late comment bytes after a parser error. Total
failure-precedence equations still need audit against the chosen profile; this
note does not change compiler diagnostic precedence.

## Continuation condition

Pause isolated helper and budget expansion until one complete definition package
and integrated proof recipe has a defensible feasibility budget. Account for
every theory declaration (including unused clauses), owner source/tape/limits
and root, admission, scan joins and projections, reversals and parsers, opcode
dispatch, serialization, count/limit/assertion checks, error propagation,
fragments, flattening, equality, framing, cumulative allocation, depth, and
runtime. State-dependent composition cannot assume shared local token proofs
erase its cost. Separate measured numbers, algebraic projections, and missing
quantities; no complete cost or larger budget is justified yet.

Keep the existing theory entry point with source admission, token recognition,
instruction/emission transitions, and output composition as helper modules. Keep
arithmetic shared and add files only when definitions need them. Pick a coherent
budget only after the complete package and recipe expose all costs and sharing
assumptions. Finishing the package alone does not close the source-owned
certificate, mutation/resource tests, or acceptance. Pausing neither abandons P1
nor authorizes new language rules, checker rules, or host producers, nor blocks
other bootstrap work. Ordinary engineering choices stay engineering choices, not
language questions.

The [cost review](../../../../wiki/drafts/reference/bootstrap_cost_review.md)
holds a derived ledger for this design on the historical 47,756-byte subject at
`d19361fe4deae73e1b488a940a872fec1ed885cb`: the state census (17,130 distinct
leaf states with count in state, 1,521 without), the shared successor counter
(2,122,796 work and 4,667,320 request bytes), and the ~675,017 work ceiling
under the old pair arena. Its verdict: removing output-history carriage is the
right direction, but every derived scenario still exceeds the selected budgets
by an order of magnitude, so the pause stands until the complete package and
recipe pin the extrapolated coefficients.
