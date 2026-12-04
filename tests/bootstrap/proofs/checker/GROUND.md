# Sorted ground terms and owner root

[Inner format](FORMAT.md) | [Theory formation](FORMATION.md) | [Calculus](README.md)

`check_derivation_ground()` runs theory formation and then validates the owner
and witness ground-term tables plus the owner root. It does not check whether
the root terms are equal, verify proof rows, unfold definitions, or verify the
authenticity of the theory or proposition. A `Grounded` result does not mean the
proof was accepted.

## Admission and check order

Call `form_derivation_theory()` first and pass any failure through unchanged.
Only tag 4 allows ground checking to proceed. Layout checking has already
verified every word and record across all three sections, including the
still-unchecked proof rows.

Build two separate immutable row-offset indexes for the owner and witness
tables using the same balanced tree as theory formation. Read the table counts
at `theory_end + 4` and `proposition_end + 4` using offsets from the saved
framed result, never from certificate-supplied pointers. Then check items in
this order:

1. Every owner term in row order, including unused terms.
2. The owner root's left reference, right reference, and matching sorts.
3. Every witness term in row order, including unused terms.

For each application, look up the symbol in the tag-selected constructor or
function index, check exact arity, and check children in argument order. An
invalid symbol fails at the symbol field; wrong arity fails at the
argument-count field. For each child, check the reference before its inferred
sort; either error fails at that child-reference field. Layout checking already
rejected variables and unknown tags. Any formed function may appear in ground
terms: definition-order and structural-decrease rules apply only to definitions,
not to closed calls of valid functions.

Let `R` be the owner term count and `V` the witness term count. Owner row `i`
can reference only `1..i-1`. Witness row `j` has global ID `R+j` and can
reference only `1..R+j-1`; lookups in `1..R` go to the immutable owner index
and the rest go to witness ID `reference-R`. Zero, self, forward, and cyclic
references fail. Witness rows cannot redefine owner rows or fill in a missing
owner child. Both tables use the formed symbol signatures, and neither can
reference clause-local template rows.

Each checked child's result sort comes directly from its symbol signature, with
no recursive expansion or unchecked sort annotations. Duplicate rows and
repeated children are valid. This stage does not equate distinct row IDs or
evaluate functions.

The two root fields sit at `proposition_end-8` and `proposition_end-4`. Both
must reference `1..R`, even if a witness row holds that ID. An invalid root
reference fails at its own field. A sort mismatch fails at the right field once
both references pass. An empty owner table therefore fails at the left root
field. Distinct roots of the same sort are valid here; the proof must justify
their equality later.

All new semantic errors return tag 1, code 8 `ground_terms`, the failing
request-byte offset, and zero for limit and requested. Earlier layout, theory,
and resource errors keep their original fields. No partial ground state escapes
on failure.

## Work, allocation, and depth

This stage adds no arbitrary term-count or depth cutoff. The request size limit
already bounds `N=R+V` below 8,519,680 (< 2^24) because each ground record uses
at least four words including its length, so the global ID sum fits in a u31
word. Each index is built once; row and child loops are tail calls. Index lookup
takes at most 24 tree steps, and symbol lookup at most the formation bound of
21. Logical term depth does not use native recursion or allocate expanded trees.

With `H` total child-reference fields, validation visits `N` rows and `H`
children with bounded index lookups, plus constant-time root checks. Index
building visits linearly many nodes. The checker performs no linked-list scans,
repeated table searches, per-child allocations, or term evaluation. The request
size bounds `N` and `H` before any loop or allocation runs. These are structural
work bounds, not host timeouts.

The two indexes allocate at most `3N+4` pairs including temporary build pairs;
the shared checking context uses two pairs, and the final result uses at most
four. This stage adds at most `3N+10` cumulative pairs. Combined with theory
formation, the request uses at most `2W+3N+32S+26` pairs, where `W` and `S` keep
their formation meanings. Under the independent bounds (`W <= 2^21`,
`N < 8,519,680`, `S <= 65,536`), this stays below 31,850,522 pairs inside the
3,387,293,850-pair Gamma arena. Unreachable pairs still count. The
[combined checking ledger](CHECKING.md#complete-generic-execution-provision)
adds later comparison, substitution, and proof stages, and the
[comparison session](COMPARISON.md#work-and-allocation-provision) adds its
completed-pair memo and pending frames. These limits are adjustable
implementation choices, not calculus rules.

## Private grounded outcome

Success returns `(pair 5 payload)`, where payload is
`(pair formed (pair owners (pair witnesses proof_table)))`. `formed` is the
formed-theory payload; the two indexes keep owner and witness rows separate.
`proof_table` is the byte offset of the proof-count field right after the
witness rows, not an index or a claim that the proofs are valid. The accessors
are `grounded_theory`, `grounded_owner_terms`, `grounded_witness_terms`, and
`grounded_proof_table`. `grounded_term_lookup(payload, identity)` routes global
IDs through the two indexes and returns scalar zero for invalid IDs before
descending.

The diagnostic entry writes tag 5 followed by eight little-endian u64 words: the
three section ends, `R`, `V`, left root, right root, and proof-table offset.
Failures write tag 1 or 2 plus their four u64 fields. Exit status zero means
only that the diagnostic output was written. No production proof-accepting
`main` exists here.
