# Stable index identity and proved compatibility

Ratified 2026-11-06. Implementation stays open under
**OPERATOR-MACHINE-SUPPLY** in [TASKS.md](../../../TASKS.md).

Previously, adding a valid algebraic law could break canonical identity between
two symbolic type arguments because the active law set and 64-term expansion
cutoff drove signatures, conformance matching, and specialization keys. The new
design keeps a small fixed identity profile and uses checked algebraic proofs
to pass values across differently written indexed types.

## Decisions

- [Canonical identity](../../spec/proofs/contracts.md#stable-canonical-index-identity)
  applies transparent aliases, closed evaluation, and fixed associative,
  commutative, and identity-element rules per core operation. It keeps the
  exact carrier, arithmetic policy, and chosen operation, with no blanket
  integer algebra.
- User laws—associativity, commutativity, literal links, and distributivity—
  prove value compatibility without changing keys. Proofs can be found
  automatically or cited explicitly.
- Identity never expands terms and drops the mutual-distributivity exception.
  The canonical profile stays published and versioned, while search policy is
  separate provenance rather than another identity dialect.
- Root Build setting `builder.proof.index_expansion_terms` is a positive `u64`
  (default `64`) capping summands per attempted proof expansion.
  [Policy and usage](../../spec/build/configuration.md#proof-work-policy) live
  under sponsor authority, independent of other resource ceilings.
- Raising this budget must keep every proof found at a smaller budget when
  other inputs and resources stay sufficient. Published proofs and generic
  derivations travel without re-search; checking them still owes its own trust
  and resource admission.
- Canonical matching never runs proof search. Compatibility proofs cannot pick
  a conformance, infer an ambiguous index, merge declarations, or rename a
  specialization. Shared aliases support APIs needing exact identity. Distinct
  symbolic keys may generate separate specializations; closed equal constants
  still share keys, and backend deduplication stays optional.
- [Same-family record transport](../../spec/proofs/contracts.md#exact-matching-and-evidence-transport)
  (2026-11-14) extends value admission to explicit implementation records
  without changing selection rules. It keeps their machines and requirement
  bindings, checks dependent evidence and source handback, and needs no
  forwarding members (`SAME-FAMILY-RECORD-TRANSPORT`).
- Adds no new generic argument, cast requirement, keyword, implicit algebra,
  runtime proof op, or polynomial source syntax.

This is a semantic migration, not a wrong-code bug fix. The spec already
allowed compatibility proofs beyond the canonical cutoff; this removes unstable
declaration keys without inventing transport or claiming every algebraic
equality is decidable.

## Implementation route

1. Inventory core operation/profile entries, carriers, and policies. Implement
   fixed canonical simplification apart from user-law search, preserving the
   source operation and its formation proof. Refuse unsupported input instead
   of letting keys depend on partial search.
2. Remove law-sensitive expansion and user-law simplification from
   `open_index_identity.rs` and every identity producer or consumer. Move
   `OpenIndexOperationSelection` evidence into compatibility proving without
   dropping selected-operation or conformance authority. Keep canonical
   ordering, schema provenance, and closed evaluation aligned through
   inference, specialization, and publication.
3. Run the normal prover on value admission, checking each rewrite's exact
   operation, law instance, premises, and formed operands. Keep literal links
   and theorem guarantees available, and transport derivations across
   substitution and Checked/Terminal interfaces without re-search.
4. Add the Build field, normalized proof policy, sponsor accounting, and
   recorded search limits. Resolve policy for staged discovery without letting
   an unevaluated Build setting approve itself. Build budget monotonicity into
   the search schedule rather than assuming it from an ad-hoc heuristic.
5. Publish and verify compatibility proofs apart from canonical keys and
   discovery receipts. Bump identity versions and codecs together; reject or
   explicitly migrate old artifacts instead of reinterpreting law-expanded
   keys. This plan reserves no wire-tag numbers.

## Acceptance

Reuse `open_index_distributivity` (all nine transport places) and the
`literal_linked_index_identity` fixtures. Keep their value, ownership, and
execution checks while moving proof ownership. The sample's
[historical results](../../../samples/cli/facts/open_index_distributivity/README.md)
are not fresh validation of this design.

- **Stable keys:** equivalent core AC/unit forms share keys; distributively
  related symbolic forms and user-law-only equalities keep separate keys.
  Changing the proof budget or adding a valid reverse law does not alter
  canonical normalization. Keep contract dependencies and exact selected
  operations intact.
- **Policy correctness:** never infer signed saturating reassociation from a
  primitive carrier; Wrapping keeps its modulus; Exact keeps every intermediate
  overflow check. Neither key simplification nor proof rewrites may skip
  formation checks. Keep foreign-algebra, false-law, missing-law, and unproved
  premise negatives.
- **Compatibility:** automatic transport across local, field, parameter,
  call-result, join, const-name, nested-machine, other-machine, and target-body
  places uses carried evidence. Cover noncommutative associative chains and
  computed index substitutions without source-shape recognizers or caller hacks.
- **Mutual laws:** a valid forward proof still works after adding its reverse
  law. Audit the old `mutual_distributivity` negative—failing solely due to the
  retired canonical exception is no longer wanted; reclassify only with real
  source and execution evidence. Conditional laws still require proved premises.
- **Budget boundaries:** test 64 and 65 terms, a larger explicit budget,
  theorem-assisted proofs past the budget, and a large valid type needing no
  equality proof. Failures report unresolved equality or search exhaustion, not
  inequality. Raising the budget preserves earlier passes and never changes
  keys or selections.
- **Exact matching:** value compatibility does not make differently spelled
  symbolic conformance or signature applications identical. Shared aliases and
  common generic indices work; ambiguous inference still rejects. Closed
  constant evaluation and optional code deduplication stay separate.
- **Separate consumption:** build a library proof under a larger discovery
  budget and consume it under a smaller one, verifying retained evidence once
  at the trust boundary. Reject tampered subjects, operations, premises,
  substitutions, and malformed proof evidence records. Keep verification exhaustion apart
  from discovery exhaustion and producer receipts apart from consumer charges.
- **Carry-through:** run the admitted programs through the lowered-form
  checker, serialized/reloaded Terminal Psi, interpreter, and native execution
  on hosted targets.

This supersedes or narrows `bounded-canonical-index-normalization` and
`literal-linked-index-identities` in
[proof contracts](../../spec/proofs/contracts.md#licensed-normalization).
Retiring the operator introducer and lowering qualified operator shapes in the
same task remain separate open work.
