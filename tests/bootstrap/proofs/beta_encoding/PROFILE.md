# Beta theory component profile

[Theory and ownership](README.md) | [Executable gate](../beta-encoding-theory/README.md)

This profile covers the source-owned theory emitter and finite diagnostic
equations. It does not profile the certificate producer or the accepted
whole-source artifact.

## Emitter

The marked test entry plus the 32-member source closure is 3,415 lines and
130,574 bytes (SHA-256
`821150c880278ed80c03a3fb0d6a49127fcb2fa6aa158e1baa89d2bd952fd56e`). It accepts
only empty input (130,578 framed bytes); nonempty input exits with status 1 and
empty output. The emitted section is 116,900 bytes (SHA-256
`6bbdd15abac8060a9c5718f58944f758c5c647c1aae827d92f61231b01c3987c`). Test pins
check these exact bytes for integrity; they are not arithmetic operations,
checker rules, or artifact authentication.

The emitter has 126 Gamma functions, max arity 10, at most 12 nested body lists,
and at most 440 active bindings in the generated automaton-clause emitter. All
constructor, clause, function, variable, cell, and header loops are tail calls
with fixed finite counts. The emitter allocates zero pairs; its marked entry
allocates one result pair.

A static call-path audit needs at most 17 call contexts and 18 frames, counting
pending calls during argument evaluation. Ignoring tail calls, the longest
acyclic call chain is 15 functions through the theory, vocabulary,
encoder-vocabulary, scalar-constructor, and word writers, plus pending
classification during clause calls; tail-only self-loops add no contexts. Thus
`18 * 450 = 8100` binding rows suffice. Allowing 16 slots per expression level
and 13 levels per frame gives at most `18 * 13 * 16 + 32 = 3776` temporaries,
well below the evaluator's 524,288 limit. These are conservative static bounds,
not runtime peaks; any change to the closure or entry needs a fresh audit.

## Checked finite requests

The generic checker diagnostic is 63,512 bytes under the
[existing checking profile](../checker/CHECKING.md). The emitted theory has
`S=18, C=361, A=40, F=107, W=29224` and a formation work estimate of 163,160.
Every clause and proof row is checked, including unused ones.

| Positive batch | Proof rows | Required cumulative checking work |
| --- | ---: | ---: |
| All lexical equations | 1,024 | 137,781 |
| All nibble joins | 768 | 10,757 |
| All high/low nibble splits | 512 | 68,869 |
| All composed split/join round trips | 1,792 | 84,741 |
| Thirteen fixed-width Word cases | 13 | 928 |
| Counter byte helpers, each 128-case half-table | 128 | 9,029 or 25,413 |
| Nineteen separate checked successor cases | 21..84 | 290..3,341 |
| All ordered nibble pairs | 768 | 10,757 |
| Twelve separate byte comparisons | 19 | 204..1,284 |
| Thirty separate word comparisons | 177 | 2,004..10,644 |
| Encoder lexical predicates | 47 | 913 |
| Encoder choosers | 17 | 175 |
| Encoder state/fragment accessors | 84 | 1,696 |
| Encoder list operations | 48 | 643 |
| Source admission | 129 | 2,551 |
| Hexadecimal parsing | 226 | 5,888 |
| Token-automaton single steps | 835 | 15,240 |
| Token-automaton fold/end | 201 | 3,892 |
| Token classification | 4,360 | 60,538 |
| Output emission | 403 | 7,297 |
| Operand/mnemonic dispatch | 534 | 10,978 |
| Scan flush | 1,088 | 20,511 |
| Scan finalization | 765 | 13,725 |
| Tiny end-to-end encode, valid | 7,657 | 123,466 |
| Tiny end-to-end encode, rejected | 6,145 | 100,183 |

[theory/stepper.omg](../beta-encoding-theory/theory/stepper.omg) generates the encoder batches
by replaying ground calls from [theory/encoder.omg](../beta-encoding-theory/theory/encoder.omg)
through their clauses into ordinary certificate rows, checked by the unchanged
generic checker. The largest encoder request is 418,156 bytes (valid end-to-end
encode).

The [gate's work derivations](../beta-encoding-theory/README.md) derive clause
selection, indexing, visit/resume steps, ground comparisons, rule checks, and
root checks independently of runtime output. One Word unfolding takes 17
template visits, 17 resumptions, and 16 ground comparisons; none of its eight
bytes is copied unchecked.

Among the non-encoder batches, the round-trip batch is largest at 188,888 bytes
and 1,552 ground terms (252,396 framed bytes with checker source). Across these
finite families, the pair bound stays at most
`63752 + 137781 * 48 + 128 = 6677368`, well inside the 3,422,453,760-pair arena.
Each vector runs in its own evaluator process; accounting never resets
mid-request. Bad Word arities and semantic corruptions must return exact
checker rejections; timeouts, evaluator failures, and truncated outputs are
never verdicts.

Counter proofs compose carry selection and increment via ordinary rules. The
max-Word case proves Overflow rather than wrapping or hitting a resource error.
These finite requests fit the checking profile without establishing the cost of
a full-source certificate.

Ordering proofs cover all 256 nibble pairs, byte priority cases, and full words
covering every highest differing byte plus exact/adjacent Beta capacity limits.
Word proofs normalize all eight byte comparisons before combining them, so a
decisive high byte never hides unchecked rows. Ordering requests use at most
144,996 bytes, 531 ground terms, 768 proof rows, and 10,757 work.

On macOS arm64, the gate passed two identical emissions, three nonempty-input
refusals, and all 181 checker diagnostics: emission took 2.453..3.035 s,
exhaustive nibble ordering 14.221 s, the 12 byte comparisons 9.520..9.701 s,
and the 30 word comparisons 10.329..10.739 s. These are scoped observations,
not semantic limits or portable speed guarantees.

## Full-subject certificate measurement

The measurements below apply only to the historical Gamma source and tape at
`d19361fe4deae73e1b488a940a872fec1ed885cb`, read and hash-checked directly from
Git. None was repinned to the current evaluator, and none gates ordinary
bootstrap work.

The stepper reconstructed `encode_Beta(S, 0x4000000, 0xfffffc) = Success(T)` for
that historical subject — the 47,756-byte Beta source as a midpoint-split Source
tree (22,339 interned owner terms) and the 8,575-byte tape — and produced the
full untrusted derivation in 24.1 s at ~2.8 GB peak RSS on macOS arm64:

| Quantity | Measured |
| --- | ---: |
| Owner proposition bytes / terms | 534,208 / 22,339 |
| Certificate bytes | 134,800,268 |
| Witness terms | 2,130,039 |
| Proof rows (unfold / trans / congr / refl) | 3,182,484 (1,018,573 / 1,157,485 / 936,597 / 69,829) |
| Maximum proof depth | 204 |
| Total request bytes | 135,451,492 — inside the selected 136,314,880-byte request extent |
| Projected checker work | ~45-52M — ~70-80 times the 655,360 provision and the ~675,017 pair ceiling |

The derived result is `Success(T)` for the real tape. The checked-in stepper
reproduced every number at `6a1751fe08` on macOS arm64 (24.2 s, 0 symmetry rows,
max premise depth 204 where a premise-free row has depth 1), and again on Linux
x86-64 at `87d8b22713ff` under Python 3.10 (23.8 s, ~2.3 GiB peak RSS,
byte-identical sizes and row counts). Running
`tests/bootstrap/proofs/beta-encoding-theory/run.sh --full-subject` reproduces
production on any Omega host without an evaluator seed, pinning the theory
reconstruction, subject hashes, and all counts to catch drift. With its
floor-half midpoint split, the owner table has 22,253 terms / 532,144 bytes and
the complete request is 135,485,028 bytes (3,182,974 rows: 1,018,733 unfold /
1,157,751 transitivity / 936,662 congruence / 69,828 reflexivity / 0 symmetry,
max depth 204, ~30 s and ~2.3 GiB on Linux x86-64) — a ~0.03% size difference
from the first run's unpinned split, deriving the same equation within the
chosen limits.

The census from that run resolved the retained-role audit: every rule except
symmetry appears, all 107 theory functions unfold, 359 of 361 constructors
appear (S_EMPTY and A_EXHAUSTED do not), and 1,911 of 2,811 clauses unfold.
Symmetry stays as one of the five core rules; the uncalled TokenClass chooser
(function 62) was removed; S_EMPTY and A_EXHAUSTED stay for the Source base case
and distinct exhaustion results; and unexercised clauses stay for totality on
malformed inputs.

The certificate also exceeded the evaluator's former 16,777,212-byte output cap;
AlphaBootstrapV5 raised that cap to 135,266,304 bytes. Owner decision
`beta-encoding-certificate-admission` chose larger native memory backing
([checking ledger](../checker/CHECKING.md#complete-generic-execution-provision)).
All coupled limits are now landed: `implementation/admission/extents.gamma`
allows 136,314,880-byte requests (fitting the 135,485,028-byte request),
`implementation/comparison/session.gamma` sets the 67,108,864-unit work cap, and
AlphaBootstrapV5 supplies the 137,363,456-byte evaluator frame and
3,422,453,760 pair nodes (above the 3,387,293,850-pair bound). A full checking
run still has not finished: projected work comes from 13.9–16.5 work/row on the
encoder batches, and the 2026-09-27 macOS arm64 run hit the 43,200-second
timeout without reaching `Checked`. This producer is one straightforward design,
not a lower bound; the
[cost review](../../../../wiki/drafts/reference/bootstrap_cost_review.md) lists
reduction options and confirms the remaining gap is structural.

Windows runtime validation was not run in this session; the gate shares one
shell/Omega entry point for Windows x64 (Git Bash), macOS arm64, and Linux
x86-64. Full-source certificate acceptance remains open on the routes in the
cost review.
