# Typed-to-one-sorted encoding for matching logic

Exploratory draft, not an accepted design or implementation task. It addresses
one item in the [comparison checklist](matching_logic.md#possible-bounded-comparison):
encoding `Nat`, `Int`, `address`, slices, and a user sum into the one-sorted
finitary basic matching logic Chen and Rosu prove complete, noting what trust
the encoding shifts rather than eliminates. Nothing here is admitted authority:
every encoding clause is an assumed axiom unless a checked producer derives it.
Delete this draft once the comparison decides on the encoding or drops the
matching-logic route.

## Setting

The target logic is one-sorted: every element in every model shares one
universe. Because Omega's `mathematical_core` tracks `Sort`/`Level`/`Term` on
every term, encoding Omega types replaces syntactic sorts with membership
predicates — `Nat(x)`, `Int(x)`, `Addr(x)` — plus explicit disjointness and
definedness axioms that a typed system gives for free. Every membership check
is a definedness pattern (`x ∈ T` must be provable or refutable for reachable
`x`), and operations carry definedness preconditions so untyped junk elements
(below) cannot satisfy them accidentally.

## Encoding table

| Omega type | One-sorted pattern | Obligations the sort carried |
| --- | --- | --- |
| `Nat` | `Nat(x)` | Totality of constructors; closure of `+`, `*` over members |
| `Int` | `Int(x)`, disjoint from `Nat(x)` | Signed range per width; disjoint from `Nat` (`Int` is not `Nat`'s nonnegative half) |
| `address` | `Addr(x)` | Interpreted under the target's address model; membership grants no storage or access authority |
| `u64 in Small` for a predicate domain requiring `self <= 3` | `Nat(x) ∧ 0 ≤ x ∧ x ≤ 3` | Base-type membership plus the declared bound; updated on each revision |
| `@[T]` slices | `∃b l. x = ⟨b, l⟩ ∧ Addr(b) ∧ Nat(l) ∧ ∀i < l. T(b + i)` | Bounded quantifier over pointees; injective pair constructor |
| user sum (`enum`) | `Sum(x) ⟺ ⋁_k (Tag_k(x) ∧ Payload_k(x))` | Pairwise disjoint tags, exhaustiveness, per-arm payload membership |

Because `Int` and `Nat` share integer elements in standard models, either keep
them strictly disjoint or refine one shared `Integer` predicate
(`Nat(x) ≡ Integer(x) ∧ 0 ≤ x`, `Int64(x) ≡ Integer(x) ∧ -2^63 ≤ x < 2^63`) —
conflating them silently changes what `x : Int` implies about `-1`. The
single-predicate refinement approach keeps junk-model reasoning uniform.

## Sort membership

Membership does the heavy lifting: every typing judgment `x : T` turns into the
definedness pattern `x ∈ T`, with two consequences:

- Quantifying over `Nat` quantifies over a predicate rather than a sort, so the
  axioms must explicitly state closure, induction schemas, and disjointness.
- A predicate-only domain combines base-type membership with its clauses. For
  `domain u64::Small(value) requires value <= 3;`, learning `y ∈ (u64 in Small)`
  must yield both the base type and bound (`Nat(y) ∧ 0 ≤ y ∧ y ≤ 3`), and
  predicate formation must be total. Normal contracts and guards establish the
  same bound without inventing a separate scalar range type.

## Definedness

One-sorted models contain elements where a predicate is false, so partial
operations like division or slice indexing require explicit definedness
preconditions (`⌈i < l⌉` on `b + i`) rather than typing rules. Omitting a guard
yields unprovable or vacuously true goals that blame the proof producer
incorrectly. Each table row lists its definedness preconditions beside its
membership pattern.

## Junk models

The single universe includes junk elements belonging to no Omega type. Junk
must never satisfy typed claims or make universal claims vacuously true.
Quantifiers must therefore guard on membership (`∀x. T(x) → φ`) rather than the
bare universe, and any comparison reporting "holds" must verify that the
intended model actually inhabits `T` (otherwise `∀x. T(x) → φ` holds vacuously).
That non-emptiness check is comparison evidence, not an axiom.

## Revisions

A revision happens whenever a bound or premise tightens mid-proof — a narrower
range, a reborrowed referent, or a smaller slice window. Each adds a stronger
membership assertion for the same element (keeping `x ∈ Nat` while tightening
`x ≤ l` to `x ≤ l'`) without invalidating the older fact. An imported proof
that swaps in the tighter predicate without deriving it from the weaker one
adds a trusted translation assumption rather than a checked step.

## Borrows and multiplicity

Ownership is a type property over the same underlying value: `@T`,
`@mutable T`, and `@write T` are loan modes ([ownership and
multiplicity](../../spec/language/ownership.md)). In one-sorted form, loans
become membership classes `Loan_k(x)` for `k ∈ {shared, mutable, write}`, with
disjointness axioms barring `Loan_mut` from coexisting with another
`Loan_shared` or `Loan_mut` over the same region (shared loans duplicate;
exclusive loans do not). Reborrows use a `ChildOf(x, y)` predicate inheriting
the parent's region. Because these axioms alone prevent mutable aliasing, they
carry the highest trust and form the main audit boundary.

## Evidence record

Following the parent note, log the logical fragment (one-sorted finitary basic
ML, no fixpoints unless bounded certificates supply them), rule and semantics
versions, exact subject, target capsule, observation profile, bridge graph, and
assumptions. Citing completeness grants no authority — encoding semantics as
axioms shifts trust into the axiom set. Run identical pinned positive and
negative cases on both routes before making any cost claims.
