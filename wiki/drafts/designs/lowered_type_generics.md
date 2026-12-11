# Type and value parameters on the lowered form

A generic declaration must hold for every input its requirements allow, not
just the instantiations called today. This note records the representation
rules for checking that on the lowered form; it is not a second checker, a
fixed list of supported types, or a coverage report.

[Generics](../../spec/language/generics.md),
[validation subjects](../../spec/build/validation_subjects.md), and
[the lowered-form design](check_on_lowered_form.md#the-gate) govern acceptance.
The checker and generic tasks in [TASKS.md](../../../TASKS.md) own delivery;
delete this note once they carry its constraints.

## What the specification asks

Check every generic declaration in a validation subject under its full written
requirements, even when no caller instantiates it. An unused dependency does
not become a validation subject merely because it is bundled.

A type equation determines which operations and values are available in its
scope—never permission to pick type identity via arbitrary proof search.
Contracts keep normal formation, type, ownership, loan, and termination checks.
An abstract callable is checked against its requirement, not a particular
implementation.

Specialization keeps exact parameter-to-argument mappings, selected operations,
and carried proofs. A consumer's smaller proof budget must never force
re-proving an already established derivation. Publication and cross-build reuse
follow [producer admission](../../spec/terminal-psi/product.md#publication-and-separate-consumption),
not an unconditional receiver replay rule.

## Three kinds of parameter

| Parameter | Required treatment |
| --- | --- |
| Value, such as `const COUNT: u64` | An exact symbolic value with its declared type and requirements. Specialization substitutes the actual value, not its text spelling. |
| Opaque type `Element` | A rigid type parameter with only its declared structural properties and operation contracts—never assumed width, layout, or comparison. |
| Explicit finite family, such as `Element == u32 || Element == u64` | Check every allowed alternative, used or not. Static equations refine operations and guarded contracts in scope. |

A runtime-capable value parameter does not automatically ask for separate
specializations; follow its source contract and ordinary argument semantics.
Value-dependent array extents and generic types must preserve parameter
relationships instead of collapsing to whichever literal one caller passes.

### Opaque types

Moving, storing, returning, and borrowing an opaque `Element` preserve its exact type
and ownership. Copying requires the declared copy property; cleanup requires
the declared drop rule; loans track their backing storage and lifetime. An open
type like `Pair<Element>` keeps its declaration and argument list rather than turning
into a structural record keyed by field names.

Proof rules declare what properties they require. A rule needing integer width
cannot fire on an unconstrained rigid type; Boolean reasoning, contract
citations, and identity transport apply only under their actual typed premises.
Concrete placeholders must never leak extra operations, ranges, zero values, or
layout facts into a generic proof.

### Finite families

[Static type equality](../../spec/language/generics.md#static-type-equality)
allows checking an explicit finite family once per declared alternative,
regardless of caller demand, without requiring a check-only branch instruction.
An implementation may share common work while still covering every alternative.

This never generalizes to checking a symbolic integer family by enumerating a
few widths. Such a body must rely only on properties shared by all allowed
types; unsupported symbolic reasoning rejects explicitly.

## What a carried proof evidence record must preserve

Substitute exact types, values, lifetimes, and operation evidence into the
derivation's subjects and premises, and check that the result proves the target
obligation. Eliminating dead static branches keeps the match between the chosen
alternative and its checked body—dropping a dead arm never erases an obligation
in a live arm.

Local instantiation differs from admitting an external artifact. Reuse depends
on the host trusting that exact artifact and producer under the product
contract; merely holding a proof evidence record or matching ID grants no trust. Neither
path may substitute a same-named unrelated parameter or a private body guarantee.

## The alternative to reject

Checking only called specializations misses invalid unused alternatives and
uncalled generic declarations, and repeats proof search for every caller
instead of keeping established proofs. Neither shortcut satisfies the generic
contract.

## Recommendation and order

Keep value parameters symbolic at their declared types, opaque types rigid
under declared properties, and finite-family checks complete. Reuse normal
lowered operations and proof checks rather than adding a generic source
interpreter or keeping a duplicate representation alive for old experiments.

A focused end-to-end test covers one declared family and its instantiations,
paired with an invalid unused alternative or weakened requirement as its
negative control. Keep calls, returns, contained loans, and publication intact
where used; an earlier unsupported-feature error does not prove the intended
check fired.

Follow current task priority. Historical experiments, stand-in encodings, pass
counts, and retired proposals live in Git, not here. This note asserts no
timing or performance results.
