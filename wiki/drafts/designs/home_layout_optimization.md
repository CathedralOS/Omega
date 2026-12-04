# Home-layout optimization

Ratified 2026-11-07. The compiler may compact internal layouts, including
dropping a sum's separate tag, while keeping language semantics and layout
commitments intact. This lifts the blanket ban on niche layouts without adding
syntax, required manual encodings, or stricter repair-window rules.

The normative rule is [home-layout realization](../../spec/layouts/plans.md#home-layout-realization).
It permits any sound layout rather than prescribing one eligibility algorithm;
a two-case zero/nonzero encoding is only an example, not a required byte
layout. ABI contracts, layout queries, same-storage recasts, and other allowed
observations constrain the choice. The compiler may transform both sides of a
recast together when all observations stay compatible. Any optimization must
preserve allowed uses or fall back to a compatible layout.

## Implementation work

Track this work under `LIBRARY-REPRESENTATION-FAMILIES` in [TASKS](../../../TASKS.md).

- Record the chosen case encoding and geometry in the validated plan and carry
  its identity through construction, projection, matching, storage, cleanup,
  layout queries, recasts, and native codegen. Psi must agree on case semantics
  and target-layout queries, though its host objects need not share native byte
  layouts.
- Prove genuine encoding disjointness. Unknown zero validity or gated
  construction alone cannot justify a niche. Keep search heuristics in the
  implementation's policy rather than adding a mandatory three-way declaration
  judgment to the language.
- Preserve legal predicate repair, payload borrowing, case inspection, and
  cleanup. Handle allowed survivor and recovery paths without inventing
  unwinding or treating surviving storage as dead. Keep explicit tags or a
  compatible layout whenever a compact encoding cannot support every required
  observation.
- Keep committed layouts and ABI rules intact. Coordinate transforms across
  same-storage views; never turn a recast into a copy or tighten source rules
  to make a layout fit.

## Acceptance

Show a compact optional layout and its measured size and alignment, with
interpreter/native agreement across existing value-transport places. Test zero
construction, case projection and equality, temporary predicate violation with
repair, owned cleanup, and allowed survivor paths. Negative controls must keep
correct behavior when zero is a valid payload or niche eligibility is unproved.
Verify jointly transformed recasts, equal-sized incompatible encodings, mutable
aliases, explicit ABI layouts, and consistent `size_of`/`align_of` results.
Turning on the optimization must never make legal repair or cast programs fail
to compile.
