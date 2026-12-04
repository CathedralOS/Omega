# Explicit derivation checking

[Format](FORMAT.md) | [Comparison](COMPARISON.md) | [Substitution](SUBSTITUTION.md) | [Calculus](README.md)

`check_derivation()` is the generic ordinary-Gamma entry point. It checks every
row of the proof table and verifies that the final row matches the owner root.
It does not authenticate the theory or reconstruct the proposition. The full
Beta definition package, owner-fixed proposition, complete certificate, and
artifact closure remain separate acceptance steps.

## One request, one ordered proof scan

Call `check_derivation_ground()` first and pass any failure through unchanged.
Only Grounded allows proof checking. Read the proof-table offset saved by layout
checking, never a certificate-supplied pointer. Let `P` be the proof row count.
Reject zero with code 12 `derivation` at the count field before starting
comparison or indexing.

Start one comparison session for the request. Reserve `P+1` work units at the
proof-count offset before building a balanced physical row-offset index.
Indexing does not allow forward references. Scan every row in order, including
unused rows, keeping only the latest session returned by each step. Before
checking a row, reserve one unit at its rule field (`record+4`). Validate the
left and then right global term IDs (`record+8`, `record+12`), then verify their
inferred sorts match. Bad IDs fail with code 12 at their own fields; sort
mismatches fail at the right field. Sorts come from checked symbol signatures,
never proof annotations or term expansion.

Earlier stage failures take priority over all proof errors, and each row's work
reservation runs before its semantic checks. Any rejected or incomplete step
ends the request immediately; no Boolean or resumable session can reach Checked.

## Rule order and failure coordinates

Rule tags and record shapes already passed layout checking. Each premise ID must
lie in `1..current_row-1` before lookup; the physical index never allows self,
forward, zero, missing, or cyclic premises. An invalid premise fails with code
12 at that premise-reference field.

For each structural check, call the ground comparator with both offsets set to
the field that requires the equality. Pass checker failures through unchanged,
and turn Compared false into rejection code 12 at that field. Thread the
returned session forward only on success. Never cache proof-derived equalities
in the structural memo.

1. **Reflexivity:** compare both claimed sides structurally; mismatch fails at
   the right field.
2. **Symmetry:** validate the premise at `record+16`; compare claimed left with
   premise right, then claimed right with premise left. Mismatches fail at the
   claimed left and right fields, respectively.
3. **Transitivity:** validate the first premise (`record+16`) and second premise
   (`record+20`) before any comparison. Compare claimed left with first left,
   first right with second left, then claimed right with second right.
   Mismatches fail at the claimed left, second-premise, and claimed right
   fields, respectively.
4. **Congruence:** require matching application tags, then matching symbols;
   either mismatch fails at the right field. Require the premise count
   (`record+16`) to equal the application arity; mismatch fails at the count
   field. For each premise field at `record+20+4*position`, reserve one unit at
   that field before validating its backward reference, then compare left
   argument with premise left and right argument with premise right (both owned
   by that premise field). Earlier argument errors precede later premise
   validation. Zero-arity congruence succeeds with zero premises.
5. **Unfolding:** call `compare_unfolded_terms` with the claimed IDs, local
   clause ordinal at `record+16`, and their actual field offsets. Keep its code
   10 clause/head failures and resource failures; map Compared false to code 12
   at the claimed right field. Earlier equalities never drive case selection or
   evaluation.

After all rows pass, compare owner left with the last row's left, then owner
right with the last row's right, reporting mismatches at the last row's matching
field. Orientation matters. Structurally equal duplicate or witness rows may
conclude the owner root without redefining it. Producers cannot pick a
conclusion row or accept a valid prefix followed by a bad row.

## Result and soundness boundary

Success returns tag 7 `Checked` with payload `(pair P work)`, read via
`derivation_proof_count(payload)` and `derivation_steps(payload)`. Rejected and
Incomplete keep the four-field failure payload, and Checked returns no session.
Diagnostic entries write tag 7 plus two little-endian u64 values (17 bytes), or
a failure tag plus four u64 fields (33 bytes). Exit status zero alone does not
prove success: callers must read the full diagnostic output. No
artifact-admitting production `main` exists here.

Induction over checked rows proves soundness under the formed theory:
reflexivity checks structural identity; symmetry and transitivity reuse earlier
checked equations with structurally matched endpoints; congruence matches the
same typed symbol with a checked equation per argument; and unfolding applies a
formed defining equation under checked substitution. Theory formation already
proved the theory conservative and total. The final comparisons transfer the
last equation to the owner root unchanged.

This establishes ground equality under the supplied theory, not that the theory
is the intended Beta encoder or that the root names the selected source and
tape. The artifact owner must verify those facts separately. All five rules
still depend on actual use and mutation tests in the full encoding certificate;
generic tests alone do not finish P1.

## Rule census on the complete certificate

`tests/bootstrap/proofs/beta-encoding-theory/run.sh --full-subject` reproduces
the full derivation on any python3 host and counts emitted rows per rule:
1,018,733 unfolding, 1,157,751 transitivity, 936,662 congruence, 69,828
reflexivity, and 0 symmetry rows, with maximum premise depth 204 against the 256
limit.

All five rules stay, closing the checker side of the retained-role audit.
Symmetry is a core rule of the ground-equality calculus, not a
certificate-specific shortcut: the generic checker accepts arbitrary derivations
over any formed theory, including proofs that use symmetry even though this
producer did not emit any. Dropping it would narrow the calculus to one
producer's footprint to save 555 source bytes while adding zero checking
benefit, since unused rules cost nothing at runtime. Its tests already run in
the checking gate: `positive` checks a symmetry step and a five-rule derivation,
`relations` corrupts both endpoints, `references` corrupts its premise ID, and
`resources` tests a 32,768-deep symmetry DAG.

The theory-side audit is decided in `tests/bootstrap/proofs/beta_encoding`: the
TokenClass chooser (the only theory function no clause could call) was removed,
while S_EMPTY, A_EXHAUSTED, and the 900 unexercised clauses remain for contract
reasons (the Source base case, distinct exhaustion results, and totality on
malformed input).

## Complete generic execution provision

Outer framing caps requests at 136,314,880 bytes (130 MiB), the smallest whole
MiB above the measured 135,451,492-byte full certificate request. That leaves
room inside Gamma's 137,363,456-byte (131 MiB) evaluator frame for the pinned
checker source and four-byte length prefix. Canonical and diagnostic
compositions are pinned by manifests; the artifact owner must keep its exact
entry composition and verify this framing fit. The
[checking diagnostic](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/derivation-checking/source.tsv)
is 1,391 lines and 63,512 bytes, so a max-size request takes
`4 + 63,512 + 136,314,880 = 136,382,496` framed bytes.

Formation keeps its 65,536-sort and 8,388,608-work preflights. Request size
bounds payload words below 34,078,720 (< 2^26), ground terms and proof rows
below 8,519,680 (< 2^24), and — via formation's `4W` bound (`W <= 2^21`) — a
clause's templates below 2^20. Arity and child/premise counts are physically
bounded before loops, with no extra arity or logical-depth cutoff. Lookups use
balanced indexes rather than linked lists. Index building takes at most 24
native stack frames, ground memo insertion at most 47 (for `[0,N*N)`), and
clause template memos at most 44. Row and premise loops and comparison or
substitution continuations are tail calls. A variable's ground comparison adds
one bounded suspension rather than recursing through template depth, staying
well below Gamma's 256 call-context limit.

The diagnostic composition has 208 functions, at most 15 nested body lists,
maximum arity 10, and at most 11 live bindings per function (source properties,
not input limits). A static call-path audit needs at most 57 call contexts and
58 active frames including `main`, counting pending outer calls during argument
evaluation and suspended non-tail calls. The worst path includes three
proof/premise suspensions, two contexts entering ground comparison, two entering
memo insertion, 47 recursive memo levels, two preparation contexts, and one
`main` suspension. Other non-tail cycles are bounded: index building (24), sort
marking (16), and fixed layout nesting (4). All proof scans and term traversals
are tail-recursive.

Active environments therefore need at most `58*11 = 638` binding rows (under
65,536). Allowing 16 temporaries per expression level (ten arguments plus helper
saves), 16 levels per frame (15 body lists plus return handling), and 32 fixed
entries gives `58*16*16+32 = 14,880` temporaries (under 524,288). Tail-frame
reuse resets argument temporaries and environments. These are conservative
static bounds, not runtime peaks; any changed entry or implementation must
re-audit these bounds before acceptance.

All post-Grounded work shares one 67,108,864-unit (2^26) counter covering proof
indexing, row checks, congruence premises, clause and template indexing, and
every comparison and substitution step. No rule resets or rolls back the
session. Live pending frames and completed memo entries stay bounded by consumed
units; dropped local memos and replaced frames still count toward allocation.
These caps are adjustable engineering budgets, not calculus rules.

Owner decision `beta-encoding-certificate-admission` chose larger native memory
backing over adding a composition rule for the full Beta certificate. The five
rules in [FORMAT.md](FORMAT.md#certificate-section-gce1) stay unchanged while
resource budgets grow, so no certificate relies on a premise the checker did not
derive in its own table. **GAMMA-DERIVATION-CHECKER** rederived this ledger at
the measured size and chose three coupled budgets: the 136,314,880-byte request
cap (fitting the 137,363,456-byte evaluator frame with 63,516 bytes of source
framing); the 67,108,864-unit work cap (~28% above the 44.2–52.5M projection
from 13.9–16.5 work/row across 3,182,484 rows); and the 3,387,293,850-pair arena
implied by the ledger (deeper memo trees raise the amortized constant to 50
pairs/unit). The earlier ~129 MiB, ~45–52M work, and ~2.17–2.50G-pair figures
were measurement estimates; these are the chosen limits. Because they exceed a
static binary image, Alpha allocates `M` at startup and raises buffered output
to cover the 134,800,268-byte certificate (up from 16,777,212 bytes).

That allocation landed in AlphaBootstrapV5: both audited seeds allocate `M` at
startup (`VirtualAlloc` on Windows x64, `svc #0x80` anonymous `mmap` on macOS
arm64) over `MEMSIZE = 0x2000000000` (128 GiB). The evaluator now frames the
full request at `0x10000000..0x18300000`, buffers 135,266,304 output bytes at
`0x18300000..0x20400000` (above the 134,800,268-byte certificate), and holds
3,422,453,760 pair nodes at `0x20400000..0x2000000000` (above the 3,387,293,850
bound). The work counter was already 64-bit. Seed hashes are repinned in
`tools/bootstrap/alpha/seed_env.sh`, and evaluator hashes in
`tools/bootstrap/gamma/evaluator_env.sh`. No opcode changed; `M` stays a flat
zeroed array and execution depends only on tape and input. In the checker,
`implementation/admission/extents.gamma` enforces the 136,314,880-byte request
cap and `implementation/comparison/session.gamma`'s `comparison_limit` enforces
the 67,108,864-unit cap (replacing the old 8,388,608-byte and 655,360-unit caps
that rejected the full request).

Consequences of the larger memory layout: exact pair-boundary tests no longer
finish within gate time, so `tests/bootstrap/proofs/heap-boundary` and
`tests/bootstrap/interpreted/epsilon/pair-boundary` now test crossing the old V4
arena limit while keeping the full refusal fixture for opt-in runs. The
2,097,152-row function table is now reachable in theory within the request
frame, making the count preflight the active bound (quadratic index insertion
keeps it outside gate time). Native acceptance runs on Windows, macOS, and QEMU
are still required for the derived containers.

The total pair bound is `31,850,522 + 67,108,864*50 + 128 = 3,387,293,850`,
matching the arena budget. The first term covers formation and Grounded:
`2W+3N+32S+26` under `W <= 2^21`, `N < 8,519,680`, `S <= 65,536`. `P+1` units
pay for `3P-1` index pairs, reservation pairs, and proof context setup. Each
row or premise unit covers its reservation and constant coordination pairs,
while comparison and substitution charge their own steps. The
[amortized traversal argument](COMPARISON.md#amortized-allocation-argument)
proves 50 pairs per unit overall (not per single step): a memo insert allocates
up to 94 pairs on one unit, while at least 42 credits per pending level keep
completed calls nonnegative. The fixed 128-pair allowance covers one unfinished
prefix (up to 44 pairs), session setup, final Checked or failure output, and
boundary pairs — never repeated per row. The implementation must check its
allocations against this ledger.

Actual proof setup allocates `3P+4` pairs: four reservation pairs, `3P-1` index
pairs, and one context pair. Row and premise steps add at most eight pairs to
their unit (four for reservation and four for a direct failure or congruence
completion); all other checks use scalars or existing pairs. Session setup uses
seven pairs, final Checked uses two, and terminal failure uses four. Comparison
and substitution stay charged to their own steps.

Only the final diagnostic writes output: 17 or 33 bytes, far below Gamma's
output cap. Outer evaluator refusals, traps, host timeouts, and truncated
outputs are never proof results. Full-certificate size, memory, depth, and time
measurements plus an artifact-specific profile are still required.
