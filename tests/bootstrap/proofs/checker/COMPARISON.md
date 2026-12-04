# Structural ground comparison

[Ground terms](GROUND.md) | [Inner format](FORMAT.md#comparison-and-finite-execution) | [Calculus](README.md)

This module compares the syntax of validated ground terms. It does not evaluate
definitions, substitute templates, check proof rows, or accept certificates.
Syntactically different terms may still be provably equal in the formed theory:
`identity(zero)` and `zero` are not structurally equal here.

## Source-owned comparison session

`comparison_start(grounded)` creates a private session holding the Grounded
payload, zero consumed steps, and an empty completed-comparison memo.
`compare_ground_terms(session, left, right, left_coordinate, right_coordinate)`
compares two global term IDs in that session's owner-plus-witness tables. The
caller supplies byte offsets for its request fields; those offsets only label
errors and never authorize reads or alter term identity.

The caller initializes one session per request and threads each returned session
into the next call. Because Gamma's immutable pairs do not enforce linear use,
reusing an old session or creating a second one would repeat allocations without
preserving the step counter; the [proof coordinator](CHECKING.md) enforces
single-session threading. Sessions and their fields are internal, never
certificate data. After any rejected or incomplete result, stop processing the
request; no continuation exists to resume past a failed comparison.

Check the left ID and then the right ID via global lookup before any identity
shortcut, memo lookup, or charged step. An invalid ID fails with tag 1, code 9
`comparison_reference`, the matching caller offset, and zero for limit and
requested. ID validation runs even if the step budget is already exhausted. Two
equal invalid integers (including zero) do not trigger reflexivity.

## Comparison and completed memo

For valid IDs, check equal scalar IDs first, then check the completed memo.
Otherwise compare application tag, then symbol ID. A mismatch in tag or symbol
returns false immediately. Matching heads already have identical arity and sorts
from validated signatures. Compare children in argument order without applying
definition-order restrictions or evaluating functions.

Traversal uses explicit depth-first pending frames storing parent IDs, next
child cursors, remaining child count, and the previous stack. Visits and
resumptions are tail calls, so logical term depth never uses native stack depth.
When a child differs, discard the pending stack and return false. Completed
child entries may stay in the memo, but never record an unfinished ancestor. An
in-progress or interrupted call never counts as equal.

Let `N` be the total ground-term count. A memo key encodes an ordered pair as
`(left-1)*N+(right-1)`. Ground validation guarantees `1 <= N < 8,519,680`
(< 2^24), so keys are injective in `0..N*N-1` (below 2^47). Reversing the pair
produces a different key; keys are never hashes or pair addresses. Store the
memo as a sparse immutable tagged tree over `[0,N*N)` that halves the range at
each level, with shared tagged pairs for empty and true leaves. Insert true only
after all children match (or immediately for equal nullary heads); skip
insertion on identity or memo hits. Descent takes at most 47 edges, so updates
use bounded native recursion without expanding terms.

Strictly backward ground references prevent comparison cycles, and the completed
memo preserves sharing across separately encoded DAGs. Storing false entries is
not needed for soundness; repeated failed comparisons still pay the work budget.

## Work and allocation provision

Every `visit` and `resume` step checks and increments the session's step counter
before doing work, including the final resume of an empty stack. A same-ID or
memo-hit comparison therefore costs two steps, and a head mismatch costs one.
Every child comparison follows the same rules, and completing a pending parent
is a charged resume rather than a free memo insert.

The private budget is 67,108,864 cumulative steps per session. Exceeding it
returns tag 2, resource 4 `checking_work`, the call's original left offset,
limit 67,108,864, and requested 67,108,865. No Boolean or session escapes on
exhaustion, including exhaustion between a successful visit and its final
resume. This cap is an adjustable implementation choice, not a calculus rule;
measure the complete Beta certificate before claiming this budget fits it.

A memo update copies at most 47 internal nodes (two pairs each); helpers must
not allocate extra wrappers per level. The cumulative pair bound is amortized
across charged work: 50 pairs per work unit plus 128 fixed pairs per request.
With formation and ground validation,
`31,850,522 + 67,108,864*50 + 128 = 3,387,293,850` pairs matches the Gamma arena
budget. Unreachable pairs count toward this total.

The implementation uses seven setup pairs: three for the shared context, two for
shared memo constants, and two for the initial session. Each charged transition
allocates at most one of: a memo path (up to 94 pairs), a four-pair pending
frame, or a four-pair final result with its updated session. ID checks and all
other helpers allocate nothing. Terminal failure uses four reserved pairs.
Parent memo insertion and the following resume are separately charged steps.

### Amortized allocation argument

Expensive memo inserts cannot happen without the traversal steps that build up
to them. Counting every allocated pair (including dropped frames and local
memos), define credit as `50*consumed_units - allocated_pairs`, excluding fixed
setup and failure pairs. This is a proof invariant, not runtime state. The table
below includes substitution's reservation pairs:

| Transition branch | Ground pairs | Template pairs |
| --- | ---: | ---: |
| Enter children or advance to the next child | 4 | 8 |
| Insert a completed memo entry | at most 94 | at most 92 |
| Identity/completed-memo shortcut | 0 | 4 |
| Head mismatch or terminal successful resume | 4 | 8 |

At entry to a visit at pending depth `d`, credit is at least `42*d`; at entry to
a resume it is at least `42*(d-1)`. Entering children earns at least 42 credits
before raising depth. Leaf insertion spends at most 44 before resuming at the
same depth, and parent completion spends at most 44 before resuming one level
lower. Advancing to the next child earns at least 42 at the same depth.
Shortcuts earn at least 46, and a terminal resume earns at least 42 and returns
with nonnegative credit. Mismatches also end with nonnegative credit. This holds
for arbitrary arity, shared DAG visits, and immutable frame updates, not only
unary or matching terms.

A substituted variable suspends its visit after allocating four reservation
pairs, keeping 46 credits. Ground comparison starts at depth zero, so any
interrupted prefix has deficit at most 44, covered by those 46 credits. A
completed ground call returns nonnegative credit, and the local memo insert
(at most 88 pairs) leaves at most 38 of the allowed template-visit deficit.
Because ground comparison never calls substitution, suspended deficits cannot
nest arbitrarily. Dropping a local memo never refunds pairs or resets credit.

Every charged prefix therefore has deficit at most 44, and every completed call
has nonnegative credit. Bulk reservations, proof indexes, rows, and premises
allocate at most eight pairs per unit under their own budgets, creating no
deficit. The fixed 128 pairs cover one unfinished-prefix deficit, seven setup
pairs, and final result or refusal pairs. Checking stops on failure, so this
allowance is never renewed per call or row. Any future allocation or control-flow
change must re-prove these inequalities.

Live stack depth and completed memo entries are bounded by consumed steps, and
comparison pairs stay within ground term depth. There is no extra depth cutoff
or linear scan of a memo list. Host watchdogs and evaluator crashes are not
comparison results. [Checked substitution](SUBSTITUTION.md) shares this counter
and adds bulk reservations for clause scans and template indexes; a bulk refusal
reports exact `used+amount`, which may exceed the limit by more than one. Its
local memo stays separate from the ground memo. [Proof processing](CHECKING.md)
also charges its index, rows, and congruence premises to this counter.

## Private results and diagnostics

Success returns tag 6 `Compared` with payload `(pair equal session)`, where
`equal` is scalar 0 or 1 (not a proof verdict). `comparison_equal(payload)` and
`comparison_session(payload)` read those fields, and `comparison_steps(session)`
reads the step count. A false result still returns the updated session so the
caller can keep going without resetting work or memo state.

Diagnostic entries call `check_derivation_ground()` first, passing failures
through unchanged, then run explicit comparison calls. Each Compared result
writes tag 6 plus Boolean and consumed steps as two little-endian u64 words (17
bytes); failures write tag 1 or 2 plus four u64 words (33 bytes). A diagnostic
may emit several results in order, and exit status zero means only that those
diagnostics were written. No proof-accepting production `main` exists here.
