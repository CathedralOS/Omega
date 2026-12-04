# Stable reads of borrowed proof inputs

Ratified 2026-11-12 as `shared-observation-denotational-content`. A predicate
may read slice metadata, ordinary fields beside references, or data reached
through shared references whenever each read is authorized and stable. A
reference in an argument type does not forbid the predicate, and allowing the
call does not prove it returns true.

Rules live in [proof admission](../../spec/proofs/contracts.md#borrowed-proof-inputs)
and [fact validity](../../spec/terminal-psi/fact_validity.md#borrowed-read-dependencies).
Contract calls now read lent scalar, record, and slice parameters, nested
fields, array and slice elements, and shared references inside fields or
elements, checked by stage 06 in
`06_lowered-program-to-checked-program/tests/contracts/borrowed_clause_calls.rs`.
Behind a `@mutable` slice, element or referent facts reach a call only when no
write in the machine can touch that input, because a callee with that view can
write elements without changing the slice header. This note specifies required
behavior and acceptance, not fresh test runs.

## Read dependencies

The first example checks only a collection's size; the second reads an integer
through a field. In descriptive notation, not new source syntax:

```text
Held<'a> has slot: @'a u64

has_two(items: @[Held<'a>]) = (items.length == 2)
    observed input: items.length
    no observation of element contents or slot referents

slot_positive(held: @Held<'a>) = (held.slot > 0)
    observed input: slot's referent identity and its contents version
    retain relevant intermediate field/path selections
```

Both predicates pass under the usual rules: checked termination, empty reach,
failure and authority limits, and valid access. The compiler never copies
elements or the reachable graph implicitly. Unread fields still obey validity,
loan, lifetime, access, qualification, and ownership rules.

Apply these rules across records, arrays, slices, and nested paths, including
helper calls. Reuse existing place, loan, version, and call-summary tracking
instead of adding container exceptions. A helper summary must list its real
storage dependencies under normal interface rules; unknown or incomplete
dependencies stay conservative, never an empty read set.

## Stability and fact reuse

If a permitted write changes the referenced integer from 7 to 0, the reference
still targets the same storage, but the old fact no longer proves the current
value is positive. Matching pointer identity, expression spelling, or empty
reach cannot replace matching storage versions. Aliasing writes and helper
calls obey the same rule; writes proved disjoint keep unaffected facts.

Shared loans give scoped stability, not permanent immutability for every
reachable place. A proof may use an earlier captured value after storage
changes if it stays distinct from later reads. To reuse a call result, the
checker must never invent value facts, revive an expired loan, or ignore an
overlapping write.

Stable RAM reads differ from External, device, and Atomic reads under
[access contracts](../../spec/resources/access.md). Shared access alone cannot
make those reads repeatable; use an allowed runtime read and its captured
result, or a stability contract. Atomicity alone never proves two reads agree.

Allowing symbolic proofs does not permit constant materialization, exporting
runtime pointers, adding reference or slice generic atoms, extending loans, or
copying borrowed data into the evaluator. Existing staging and escape limits
stand. No keyword, special reference type, or deep snapshot is added.

## Acceptance

- Turn `fail/layouts/fixed_layout_policy_borrowed_content` into a positive
  control (or equivalent test). Its proof reads only `storage.value`;
  `Payload.left` is unread. Layout is not an exception. Test true and false
  inputs so allowing the predicate never assumes it returns true.
- Turn `fail/facts/computed_subslice_extent_nested_reference_elements_rejected`
  into a positive control for `items.length == 2` over reference-bearing
  elements, reusing frozen fixture sources instead of adding facts files.
  Element or referent writes that preserve metadata and input validity do not
  affect a length-only predicate.
- Allow predicates following shared references to read an integer, plus nested
  paths through records, array or slice elements, and helpers. Keep exact
  access, loan, backing storage, and version evidence on each path.
- Reusing a prior positive result after a permitted overlapping write from 7 to
  0 must fail to prove positivity. Cover aliasing and helper writes, unchanged
  reference fields, expired loans, and changed intermediate references. Keep
  captured values distinct from current storage; proved-disjoint writes retain
  unaffected facts.
- Helper summaries cannot drop dependencies; a missing or unknown summary never
  acts as an empty footprint or allows stale reuse. Published and local
  summaries keep their normal scope and admission rules.
- Unaccounted External, device, or Atomic reads cannot enter pure proofs via
  shared references. Keep rejection controls for invalid access or lifetimes,
  resource duplication, reference escape, and runtime-to-constant pointers.
  Valid captured reads remain usable under their own contracts.
- Carry these dependencies through source checking, proof building, allowed
  evaluation, lowering, artifact loading, and native/Psi execution. Do not fix
  only direct records while leaving slices, arrays, or helpers blacklisted.

These are implementation obligations, not instructions to weaken stale-fact
checks or edit corpus ledgers in this ratification PR.
