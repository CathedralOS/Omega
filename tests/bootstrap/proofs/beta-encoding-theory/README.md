# Finite Beta encoding theory diagnostics

Run `sh tests/bootstrap/proofs/beta-encoding-theory/run.sh` from the repository
root on macOS arm64, Linux x86-64, or Windows x64 (Git Bash) with an `omega`
compiler binary (`OMEGA_BIN` or `target/release/omega`). Missing `omega` skips
explicitly; unsupported hosts exit with status 2. The gate prints the host name;
passing on one host does not verify another.

Run `sh tests/bootstrap/proofs/beta-encoding-theory/run.sh --subject-shape` to
run [runner/subject_shape.omg](runner/subject_shape.omg) instead of the finite-equation suite.
It checks separate ByteList copies of the current evaluator source and tape,
then verifies rejection after flipping the first witness source byte. Both proof
rows are reflexivity claims; the final root is tape-list reflexivity, **not**
`encode_Beta(source) = tape`. Host code builds only diagnostic records; theory
bytes come from the pinned Gamma emitter, and every term passes the ordinary
checker. Its 900-second watchdog never grants a verdict on timeout.

The runner prints subject hashes, request bytes, term counts, work, and elapsed
time. For total length N, two separate spines take `4*N+13` work (index 3, two
row checks, two comparisons costing `4*N+4`, and four root steps), derived
before running. This measures one full-size prerequisite, not proof production,
Beta semantics, or full encoding feasibility; see the
[cost investigation](../../../../wiki/drafts/reference/bootstrap_cost_review.md).

`sh tests/bootstrap/proofs/beta-encoding-theory/run.sh --counter-cost` runs the
[counter recipe probe](runner/counter_cost.omg), which interns identical ground records
and reuses proof rows across literal successor derivations without interpreting
the theory, parsing Beta, or searching for proofs. Small requests check 1, 24,
and 257 increments (crossing the byte carry boundary), plus a corrupted final
endpoint that must fail after the valid prefix. Work charges one combined index
and root plus each retained row once.

Its final step builds the shared recipe for one increment per evaluator source
byte and prints counts and derived work without invoking the checker on that
oversized request. This tests one source-counter design, not a general lower
bound, and proves neither source length nor Beta encoding. Keep this probe only
while evaluating that strategy; it is not a required gate or production tool.

`sh tests/bootstrap/proofs/beta-encoding-theory/run.sh --full-subject` runs the
[full-subject production gate](runner/full_subject.omg) on any Omega host with `git` and the
historical Git objects — no evaluator seed is needed. The checked-in stepper
replays the full derivation for the pinned subjects over the SHA-256-pinned
theory reconstruction and checks the recorded table, rule, depth, and byte
counts exactly. It also prints the retained-role census (which rules, functions,
and constructors the certificate uses). This proves diagnostic production only;
the certificate must still be produced through the bootstrap chain and checked
under the exact profile. See [PROFILE.md](../beta_encoding/PROFILE.md) for the
numbers. Both subjects are fixed to `d19361fe4deae73e1b488a940a872fec1ed885cb`
and hash-checked; they are historical research, not admission of the current
evaluator. Missing Git history fails explicitly with no fallback or fetch.

`sh tests/bootstrap/proofs/beta-encoding-theory/run.sh --produce-request PATH`
runs the same host-side production and digest check, then atomically writes the
135,485,028-byte framed request to PATH. That file is untrusted input for the
[check gate](https://github.com/CathedralOS/Omega/tree/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/beta-encoding-check)
and grants no acceptance by itself.

`sh tests/bootstrap/proofs/beta-encoding-theory/run.sh --mutations` runs the
[mutation-control leg](runner/mutations.omg) on a native evaluator host. It rebuilds the
full-subject certificate with the stepper and requires exact checker rejections
across the [ACCEPTANCE.md](../beta_encoding/ACCEPTANCE.md) taxonomy: unmutated
control, theory clause body, source/tape roots, unknown rule tag, clause ordinal
range/case errors, swapped substitution bindings, wrong/self premises, term
arity, owner/witness partition boundary, claimed endpoints, final-root
selection, and two bad rows after a valid prefix, using the offsets and codes in
[CHECKING.md](../checker/CHECKING.md). On any Omega host,
`sh tests/bootstrap/proofs/beta-encoding-theory/run.sh --mutations-self-test`
verifies vector construction without running the checker.

The shell script resolves bootstrap roles, packs both source closures, calls
`materialize_gamma_evaluator`, and builds [runner/build.omg](runner/build.omg).
Given a prepared directory holding `producer.gamma`, `checker.gamma`, and
`evaluator`, run the built runner with
`--gate PREPARED_DIRECTORY GATE_DIRECTORY CHECKING_DIRECTORY`. The Omega runner
never rebuilds or replaces the evaluator, and both scripts propagate failures.

The pinned [producer entry](main.gamma) — 211 bytes, SHA-256
`35577d248b7745f3a6f4d2615e81bb8aae40cb8608d5fbda0be55978b544b373`, verified by
`require_beta_encoding_producer_entry_identity` in
`tests/bootstrap/proofs/sources_env.sh` — calls
[`beta_encoding_theory`](../beta_encoding/theory/theory.gamma) only on empty
input and writes raw bytes via Gamma's marked result. Three nonempty inputs must
exit with status 1 and empty stdout/stderr. [source.tsv](source.tsv) pins the
producer composition. The unmodified checking entry comes from
[derivation-checking](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/derivation-checking/README.md),
verified by `require_derivation_checking_entry_identity`.

The emitted GTH1 section holds the full error-valued Beta encoder theory. Its
length and SHA-256 must match [theory.tsv](theory.tsv) and the independent
layout in [theory/identity.omg](theory/identity.omg), and a second Gamma run must match
byte-for-byte. Host code computes only a diagnostic hash; every checker request
uses actual Gamma stdout as its theory (except the one corrupted negative test).
No host-built theory is fed to the checker, and hash checks neither act as proof
rules nor provide a general Beta parser or prover.

The finite equations mirror [Beta's language contract](../../../../bootstrap/beta/LANGUAGE.md):

| Fixture family | Positive equations | Explicit proof rows | Expected work |
| --- | ---: | ---: | ---: |
| [Lexical](theory/lexical.omg) | 1,024 | 1,024 | 137,781 |
| [Nibble joins](theory/nibbles.omg) | 256 | 768 | 10,757 |
| [Byte nibble splits](theory/nibbles.omg) | 512 | 512 | 68,869 |
| [Split/join composition](theory/roundtrip.omg) | 256 | 1,792 | 84,741 |
| [Eight-byte word emission](theory/words.omg) | 13 | 13 | 928 |
| [Byte counter helpers](theory/counters.omg), four batches | 512 | 128 per batch | 9,029 or 25,413 |
| [Checked word successor](theory/counters.omg), nineteen requests | 19 | 21–84 per request | 290–3,341 |
| [Unsigned nibble comparison](theory/ordering_nibbles.omg) | 256 | 768 | 10,757 |
| [Unsigned byte comparison](theory/ordering_bytes.omg), twelve requests | 12 | 19 per request | 204–1,284 |
| [Unsigned word comparison](theory/ordering_words.omg), thirty requests | 30 | 177 per request | 2,004–10,644 |

Each family runs in its own checker request, checking every row including unused
ones. Lexical tests cover all 256 bytes for source admission, separators,
comment endings, and lowercase hex. Nibble joins use public-to-helper Unfold,
helper-to-byte Unfold, and Transitivity; splits cover every byte both ways;
round trips add two split Unfolds, two-premise Congruence, and Transitivity
because the checker never normalizes arguments implicitly. Word tests cover
zero, max, high bit, two mixed patterns, and a single nonzero byte in each of
all eight positions, least-significant byte first.

Counter tests state both input and output words: zero, no-carry, two sets of
carry lengths 1..7, crossing the high bit, max minus one to max, and max to
`Overflow`. Success is `WordValue(Word)`; max never wraps to `WordValue(0)`.
Four 128-row batches cover every clause of byte increment and max-byte check
(the internal byte increment wraps 255 to 0, while public word successor returns
Overflow first). Each carry proof explicitly writes helper Unfold, predicate
Unfold, two branch Reflexivities, choice Congruence, choice Unfold, and
Transitivity steps, followed on success by byte increment Unfold, seven byte
Reflexivities, eight-argument Word Congruence, WordValue Congruence, and final
Transitivity. All proofs are fixed authored tables with no clause inspection or
search.

Ordering returns `Less`, `Equal`, or `Greater`. Nibble tests cover all 256
pairs; 12 byte tests cover equality, 0, 255, opposing nibbles, tied high
nibbles, and the high bit; 30 word tests cover equal words, both directions
across the high bit, every highest differing byte with opposing lower bytes, and
numeric comparisons around Beta's source limit `0x4000000` and output limit
`0xfffffc`. [theory/ordering_proofs.omg](theory/ordering_proofs.omg) unfolds all splits, nibble
comparisons, and choices with explicit Congruence and Transitivity rows: byte
proofs normalize both nibble comparisons, and word proofs prove all eight bytes
plus seven bottom-up choices plus both word unfoldings, with no search or clause
inspection.

Negative tests keep wrong lexical answers, wrong clauses, altered bodies, and
wrong roots; add corrupted joins, swapped high/low splits, skipped helpers, bad
transitivity, swapped congruence premises, and unnormalized case selection; and
corrupt word byte order, list lengths, high bits, max values, each byte slot,
and invalid clauses. Expected failure offsets come from wire record sizes, never
from checker output. The 181 vectors also include 7- and 9-field Word records
that must fail ground validation with code 8 at the argument-count field
(separate from 7- and 9-byte output-list mutations). Counter negatives corrupt
helper clauses, skip condition normalization or choice Congruence, swap
condition premises, skip increment normalization, corrupt every result byte, and
reject wrapped zero for max. Ordering adds 32 negatives (keeping all 106 earlier
vectors): flipped nibble answers, skipped helpers, bad clauses, flipped nibble
priority, signed high-bit interpretation, ignored highest differing byte,
skipped normalization/Congruence, swapped premises, and altered final roots.

Expected work counts come directly from checker accounting. Every batch pays
`P+1` for proof indexing and 4 for root checks. Lexical walks cost
`4*(1+...+256)` plus 5 per row and 3 extra per 16 Hex results; splits pay the
same nullary overhead plus two byte walks. Joins cost `high+low+24` (public
`high+11`, helper `low+6`, Transitivity 7); round trips cost
`2*byte+high+low+54` (adding 11 for Congruence and 7 for Transitivity). Each
word Unfold costs 70 (1 row, 1 clause, 18 index, 34 substitution, 16 variable
comparison); shared ground IDs make each structural check cost 2. The runner
checks the exact tag-7 count and work output.

Counter byte helpers cost `byte+6` per row (+129 index, +4 root per 128-row
batch). Public word Unfold costs 46 (1 row, 1 clause, 10 index, 18 substitution,
16 variable checks); lower carry helpers cost 80 (1, 1, 16, 46 over 22 edges,
16); the top-byte helper costs 63 (1, 1, 15, 30 over 14 edges, 16). Repeated
variable templates hit the local memo after each of the eight variables pays its
initial 2-unit comparison. A predicate row costs `byte+6`, two branch
Reflexivities 6, choice Congruence 16, choice Unfold 8 (False) or 9 (True), and
three Transitivity rows 21. Final normalization costs `byte+81` (byte Unfold, 7
Reflexivities = 21, Word Congruence = 41, WordValue Congruence = 6, Transitivity
= 7). Including index and root, carrying `c=0..6` bytes and incrementing byte
`b` uses `21+9*c` rows and `290+402*c+2*b` work; carrying 7 bytes uses 84 rows
and `3087+2*b` work; max overflow uses 73 rows and 3,251 work.

In ordering, each nibble pair `(l,r)` uses 3 rows costing `l+r+24`; a normalized
high/low nibble comparison of `(a,b)` uses 7 rows costing `a+b+l+r+54`. Byte
Unfold costs 38 (1 row, 1 clause, 10 index, 22 substitution over 10 edges, 4
variable checks). Ordering choice costs 6 (Less), 9 (Equal, checking the bound
lower result), or 8 (Greater). With `q(L)=6`, `q(E)=9`, `q(G)=8`, a 19-row byte
proof has row work `B(a,b)=2*a+2*b+ah+al+bh+bl+171+q(high_order)` plus 24 for
index and root. Public word Unfold costs 51 (1, 1, 11, 20, 18); right-word
Unfold costs 128 (1, 1, 32, 62 over 30 edges, 32) because all 16 variable
templates are distinct. Each of seven word-choice levels costs
`18+q(byte_order)` (Congruence 11, choice Unfold, Transitivity 7), plus 14 for
two entrance Transitivity rows. Every word request has 177 rows and exact work
`375 + sum(B(left[i],right[i]), i=0..7) + sum(18+q(byte_order[i]), i=1..7)`
(2,004 for equal zero words, 10,644 for equal max words). Ordering requests stay
within 531 ground terms, 768 rows, 10,757 work, and 121,144 bytes. All formulas
were fixed before execution.

Rejections require the exact 33-byte diagnostic, exit status 0, and empty
stderr; timeouts and process crashes never count as verdicts. Printed sizes and
times do not establish full-certificate size or speed. This gate proves only
these finite equations under the full theory (formation checks every clause on
every request).

[theory/encoder.omg](theory/encoder.omg) exercises encoder functions 58..107 directly across 15
batches (198 equations): lexical predicates, choosers, state/fragment accessors,
list ops, admission, hex parsing, token automaton steps/folds, classification,
emission, dispatch, scan flush/finalization, and two tiny `encode` calls (one
valid, one rejected). [theory/stepper.omg](theory/stepper.omg) generates these rows by replaying
ground calls through their clauses (not a parser or proof searcher). Seven
encoder mutations verify exact rejections for wrong clause, wrong result,
forward premise, swapped transitivity, unconcluded root, and empty proof table.

These finite tests do not complete the full proof requirement: the full-subject
`encode_Beta(S, 0x4000000, 0xfffffc) = Success(T)` derivation measures 3,182,484
rows and 135,451,492 request bytes (16.1× the earlier request limit), so it is
measured rather than accepted here. Artifact acceptance stays outside this gate;
see [complete encoding acceptance](../beta_encoding/ACCEPTANCE.md) and the
[cost review](../../../../wiki/drafts/reference/bootstrap_cost_review.md).
