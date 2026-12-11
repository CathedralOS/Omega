# Local inference and published contracts

Ratified 2026-11-11. Extracting a helper should keep useful local facts, while
separately checked clients rely only on promises the API author chose to
publish. A written precondition binds the implementation; inference must never
tighten it to make an unsafe body pass.

Named decisions: `callee-result-body-summary` and `nested-helper-caller-facts`.
Rules live in [explicit call contracts](../../spec/language/state_contracts.md#explicit-call-contracts).
Implementation and migration belong to **NESTED-MACHINE-UNIFICATION** in
[TASKS.md](../../../TASKS.md), with the [lowered checker](check_on_lowered_form.md)
enforcing the same policy. This note claims no implementation, migration, or
fresh test runs; examples show required behavior, not compiled code.

## Calls and summaries

| Call boundary | Permitted semantic facts |
| --- | --- |
| Exact checked call inside the fixed verification unit | Written contract plus checked body-derived facts. |
| Ordinary call outside the unit | Published contract; extra semantic promises must be written. |
| Abstract requirement, unknown callable, or replaceable boundary | Interface contract only, even when an implementation is nearby. |
| Generic callback | Originating contract plus explicitly published callback dependencies. |

Verification units are fixed before checking, with deterministic membership and
a saved fingerprint and boundary map in the checked artifact. Importing source,
sharing a process, optimization, or inlining never silently changes membership.
Using a local body fact records the exact body/summary dependency so edits
invalidate affected local proofs without turning an incidental constant into a
published API guarantee.

Summaries are stated over parameters, entry storage, outcomes, and results,
tracking exact paths, versions, aliasing, and ownership. Derive and check each
summary once from its body, then substitute each call's evaluated arguments and
check its entry requirements. A fact for one argument never becomes a universal
guarantee. Cyclic summaries need real invariants or induction; repeated
assumptions are not proof.

Published reach, write frames, ownership, borrow origins, and validity keep
their existing rules. Written callback-result forwarding stays available via
[result relations](../../spec/language/effects.md#callback-result-relations).
Compile-time evaluation and mathematical definitions keep their own rules. This
adds no keyword, inference flag, or runtime-check fallback.

## Entry conditions and intent

A private checked helper without `requires` may infer simple entry conditions.
Every ordinary, terminal, and recursive call must prove them, and converting to
a callable value must never hide them. Public or required machines cannot infer
narrower inputs than their published or originating contract allows.

A written `requires` is complete even on a private helper:

```text
private previous(value: u32), no requires, body value - 1
    inferred entry: value > 0
    normal result: result == value - 1
    guarded call with value > 0: accepted
    call with zero: rejected

private previous_small(value: u32), requires value <= 7, body value - 1
    rejected: the written contract admits zero
    repair: explicitly require value > 0 and value <= 7

private helper, requires true, body value - 1
    rejected: every otherwise valid u32 input must be handled
```

Writing half a precondition does not ask the compiler to infer the rest. Types,
domains, and other declared entry checks still apply. A written `ensures` sets
a minimum guarantee checked on every normal exit without blocking sharper local
result facts.

If `score` promises a result above 100 and returns 1000, local callers know
1000 while outside clients know only the published bound. Changing the body to
200 keeps that promise; changing it to 50 breaks it. Only local proofs that
relied on 1000 depend on the body.

## Separately checked traversal

Test published contract expressiveness with a library predicate `all<Predicate>(items)`
and a separately checked traversal. In math notation (not new syntax):

```text
all<Predicate>(empty)       = true
all<Predicate>(head + tail) = Predicate(head) && all<Predicate>(tail)
```

The library implements `all` with ordinary checked machines and proves the
split and join lemmas; neither `all` nor the traversal gets a compiler builtin
collection-proof rule.

The traversal accepts a static predicate and a callback promising that
predicate on each visited `u32`, and publishes `all<Predicate>` on the finished slice.
A separately checked client passes a zero predicate and a callback that writes
zero; afterward it proves the whole slice is zero without inspecting either
body or writing a custom adapter.

The proof must show later iterations cannot clobber earlier elements: the
callback proves the head, recursion proves the tail, and checked disjointness
and write frames preserve the head while visiting the tail. Scalar elements
with no extra mutable context make a clean first test. Reference-bearing
elements or mutable context need real alias and noninterference conditions—not
an assumption that `reaches none` rules out every write. A weaker traversal
that only promises safe execution stays useful without this postcondition.

If this example needs a workaround, fix the general contract-composition gap
instead of leaking library body facts across unit boundaries.

## Acceptance

- When both branches of `choose` return false, same-unit callers get
  `result == false` without writing `ensures`. Cross-unit clients do not see
  that fact until the published contract promises it.
- Keep helper-extraction precision for constants, copied values, simple math
  like predecessor, branch outcomes, and facts untouched by disjoint writes.
  Never generalize a nonconstant branch from one convenient call.
- A private predecessor without `requires` accepts a guarded positive call,
  rejects zero, and rejects conversion to a callable accepting any `u32`. Extra
  unguarded calls must still fail.
- A private `requires value <= 7` does not gain positivity from the body or a
  guarded caller. `requires true`, public omission, and trait implementations
  likewise cannot hide narrower input needs.
- A private stored-reference rank with no ambient helper bound still rejects
  because its written `<= 7` allows zero. Keep its input and operation intact;
  never pass it by silently tightening its header. Test the explicit-positive
  and omitted-private variants separately, reusing existing controls where
  possible.
- Omitted private requirements may infer; written ones stay complete.
- Check the traversal and its client in separate units. The client relies only
  on the published predicate and callback contract; a weaker callback or a
  later write breaking prior elements must fail to prove the slice property.
- Optimization, source availability, and inlining never change acceptance by
  shifting unit boundaries. Editing a body invalidates dependent local proofs;
  an edit preserving the published contract never leaks a new incidental result
  to outside clients.
- Recursive summaries cannot bootstrap their own proofs. Inference need not
  discover arbitrary loop invariants or ranks; written contracts, proofs, and
  existing work bounds remain available.
- Keep callback dependency, ownership, write-frame, and evaluation checks
  intact across both producers and the Psi/native pipeline for runnable tests.
  Missing precision never turns into permission, assumed facts, or guarded
  native code.
