# Core indexing contract migration

Ratified on 2026-11-05. This is the implementation plan for
**CORE-INDEXING-CONTRACTS** in [TASKS.md](../../../TASKS.md), not an open
proposal. Normative rules live in
[indexing and ranges](../../spec/language/expressions.md#contract-gated-core-operations),
[generic sealed primitives](../../spec/language/machines.md#generic-sealed-primitives),
[collection bounds](../../spec/language/numeric_values.md#collection-bounds),
and [Terminal structural access](../../spec/terminal-psi/structural_access.md).

## Outcome

Bracket calls must check the selected core operation's full contract through
ordinary call-contract checking, then lower straight to the sealed primitive.
No separate indexing recognizer may pick which requirements count. Named
helpers stay ordinary library code, and basic indexing adds no forwarding call
or reliance on optimizer inlining.

This covers by-copy reads of unrestricted elements, shared element borrows,
mutable access and writes, shared and mutable ranges, fixed arrays (including
const extents), slices, and bounded byte views. Keep existing overload
selection, bare-range borrowing, evaluation order, lifetime, loan, restore, and
numeric rules. This adds neither return-type-directed overload selection nor
moving non-copy elements via by-copy reads.

## Starting implementation

The Rust reference compiler still allows declaration-free builtin brackets; the
lowered-form checker (the only checker) owns steps 3 and 4 below. The goal is
to accept a well-formed declaration and prove every requirement at its calls.
Sealed catalog entries with generic and lifetime parameters are a prerequisite.

`slice_index` and `slice_range` have named callers; their `slice_views` helpers
use brackets internally. `SliceAccess` has no callers or implementations. None
of these wrappers currently own builtin indexing. This migration targets the
Rust compiler and bundled core; the Omega-written compiler must follow the same
contract when it adds indexing. Other bootstrap rungs are unchanged.

## Delivery order

1. Support generic sealed entries. Normalize type, const, and lifetime
   parameters and the full contract, restricted to trusted toolchain sources.
   Test parameter renaming, instantiation, and borrowed-result lifetime
   substitution. Reject forged same-name/same-signature declarations, bad
   constraints, contracts, or parameter kinds. Never allow arbitrary bodyless
   user machines.
2. Declare the core access families and resolve brackets to exact declarations.
   Resolving to a declaration is only plumbing, not finished contract
   ownership. The final path removes both declaration-free fallbacks and
   mandatory checked wrappers while keeping named helpers working.
3. Check every instantiated requirement through the lowered-form checker's
   ordinary call checking. Any unproved requirement refuses the call; failures
   or unknowns never become assumed facts, and proving bounds never skips
   other unproved requirements.
4. Give the lowered-form checker the facts and reasoning indexing callers need:
   const-generic extents, captured or hoisted indices, length changes on
   assignment, returned postconditions, ordering chains, range creation, and
   inclusive-end math. Preserve value versions, disjointness, and
   overlapping-write invalidation. Make these proofs work for named and bracket
   calls alike.
5. Lower each checked index site to its own Terminal `RuntimeIndex` obligation
   carrying its selected contract, exact arguments, and bounds proof. A flag
   bit alone is not a proof; keep access and loan evidence separate. Do not
   replace carried evidence with repeated proof search or move verification.
6. Delete unused `SliceAccess`, collapse redundant `slice_views`, and keep
   named helpers as ordinary checked calls to the core operations. Update the
   guide and library notice once complete.

## Acceptance and measurement

- Accept a test index operator with an extra well-formed requirement. Calls
  proving the whole contract pass; calls proving only bounds fail at the call.
  Both named and bracket calls enforce that contract.
- Prove bounds from caller requirements, branches, returned guarantees, and
  checked theorems. Keep rejection tests for wrong views, stale values,
  negative signed indices, bad endpoints, overflow, and conflicting loans.
  Forged primitives must not bypass any check.
- Reuse existing slice, array, range, byte-view, and contract fixtures and
  samples, including `field_view_index_contract`,
  `runtime_imported_slice_provider_composition_exit`,
  `imported_range_retains_backing_loan`, and `computed_subslice_extent`. Cover
  the repository's nine value placements without adding another facts matrix.
  Verify Terminal/native agreement on all four hosted targets and confirm no
  per-element forwarding calls are added.
- Verify emitted evidence rejects swapped selectors, extents, and sibling views
  in the existing receiver tests. Keep both numeric obligations and storage
  authority through Terminal and native code.
- Compare fixture changes against the fixed baseline. Any invalid-contract test
  that starts passing is a regression; a safe proof-limit test that starts
  passing needs semantic review before reclassifying. Never re-pin unexpected
  results to hide regressions.
- Measure per-function checking cost with existing tools. Keep constant and
  runtime-bound indexing cheap while preserving soundness, full contract checks,
  and carried evidence.

Done means the declared contract owns admission across this entire scope,
existing positives and negatives keep their meaning, and the old indexing-only
checker path is deleted—not merely renamed or hidden behind a new helper.
