# Bounded growth

A fixed-capacity value is valid only when every construction and write changing
its length proves the resulting live length fits capacity. Missing evidence
cannot be replaced with a guessed bound, silent truncation, or a private
default size. The author must strengthen the input or loop invariant, choose a
larger proved bound, or use explicit [core memory](memory.md) backing and
library allocation with its own authority, reach, resource, and failure contract.

[Bounded input](bounded_input.md) need not prove an entire external stream or
line fits. It writes within a supplied range and reports a full outcome when
that range fills. Returning a partial prefix is not silent truncation: later
logical reads resume the remaining input. The reader changes neither the
owner's live length nor its allocation. Callers assembling prefixes still owe
ordinary growth and owner-update checks.

## Derivation

| Shape | Required bound |
| --- | --- |
| Literal or fixed append chain | Sum of known lengths. |
| Finite cycle, fixed append length | Initial length plus checked iteration bound times append length. |
| Finite cycle, bounded element length | Initial length plus checked iteration bound times maximum element length. |
| Unconstrained symbolic product | No general finite inference from the intended linear fragment. |
| Unbounded/data-dependent growth without a finite maximum | No fixed-storage admission. |

This rule covers text, vectors, encoded output, and other capacity-bearing
values. A loop needs a relation linking progress to accumulated length, since
independent intervals alone can lose it. Derivation may use a checked
relational summary or a selected kernel-checkable length law, keeping exact
premises and trust dependencies. An established finite bound may replace a
symbolic coefficient with a constant for that obligation, but the checker never
treats an unconstrained nonlinear product as if that bound existed.

Length laws belong to the selected operation. Normalizing concatenation to the
sum of operand lengths must cite that operation's exact law, not a same-spelled
builtin assumption. A failed bounded-proof search never proves the requested
bound holds.

## Carrier invariants

An explicitly declared owned variable-fill carrier, such as `FixedVec<Element, CAPACITY>`,
has exact capacity and live length. Zero-initialization sets live length to
zero. A borrowed slice exposes only the live initialized prefix, never unused
capacity. Domain qualification may constrain elements or content but never
creates variable-fill geometry: `[Element; COUNT] in Domain` stays a fixed array of exactly
`COUNT` elements. Every length-changing mutation, assignment, call, return, case
payload, and control-flow edge must preserve:

- live length within capacity matching the initialized prefix;
- required value qualifications, such as UTF-8;
- no borrowed exposure past the live range; and
- capacity and live-length invariants across copies and transfers.

An inline `{length, bytes}` layout does not discharge these obligations alone;
checking construction while leaving later writes unchecked is invalid.

## Allocation and optimization

A proved fixed-storage path needs no allocation-service reach. Inference drops
an allocation only when checked normalized control flow proves it unreachable;
it neither creates backing nor hides reachable provider use. Failing to infer a
bound never falls back to an ambient heap. Fixed-storage and allocation-backed
variants stay separate in public type and effect identity.

A local growth bound proves only that the stated carrier or request fits—never
global peak storage, fragmentation, reuse, or allocator selection. Cycle
summaries and their Terminal evidence obey these same rules.
