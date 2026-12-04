# 0001: Initializer-based local type inference

Draft proposal — not accepted syntax or an implementation prerequisite. The
owner requested this separately from the explicit mutable-range rule. All
unannotated examples below are proposed, not current language guide syntax.
Delete this file after moving its rules into the spec (if accepted) or on
rejection.

Affected spec sections: [expressions](../spec/language/expressions.md),
[numeric landing](../spec/language/numeric_values.md#literal-landing-and-destinations),
[quoted bytes](../spec/language/data_and_literals.md#quoted-bytes),
[generic inference](../spec/language/generics.md), and guide chapters 1 and 5.

## Problem and scope

Locals currently require explicit types (`let [mutable] name: Type [= value];`)
even when generic inference or a callee's return type already fixes the exact
type, repeating information without resolving any ambiguity.

This proposal makes the local type annotation optional inside machine and state
bodies whenever the initializer determines one complete type. It does not apply
to fields, parameters, return types, uninitialized locals, named constants, or
top-level mathematical definitions.

## Proposed rule

```omega
let message = "hello";        // @[u8], not implicitly Utf8-qualified.
let count = 5u64;             // u64; the suffix chooses its carrier.
let middle = @mutable view[2..4];  // @mutable [u8], given view: @mutable [u8].
let mutable next = 0u64;          // Mutable local, fixed u64 type.
```

For calls, infer the selected callee's substituted return type: if
`make_packet` returns `Packet`, `let packet = make_packet();` has type `Packet`.
`Utf8::From("hello")` would follow the same rule if defined (this proposal adds
no new API or text conversion).

Type-check the initializer using normal expression, operator, and generic rules
with no expected local type. It must yield one complete type — including
generic arguments, domains, and borrow mode — fixed once at declaration so
later uses or assignments never alter it. Ambiguous or underdetermined
initializers ask for an annotation or explicit arguments instead of guessing or
looking ahead.

Keep the initializer's exact type and ownership: never insert implicit casts,
drop domains, duplicate ownership, extend lifetimes, or create hidden borrows.
`mutable` still controls whether the local can be reassigned, independently of
whether it holds a mutable reference. Flow-derived facts remain facts rather
than domain qualifications, and explicitly typed locals keep their existing
rules.

There is no special allowlist of inferable forms. Calls, literals, borrows,
constructions, and compound expressions all share one test: does normal typing
determine one complete type without the annotation?

## Deliberate limits

```omega
let count = 5;                // Proposed rejection: no selected carrier.
let ratio = 7 / 2;            // Proposed rejection: still anonymous numeric.
let storage;                  // Rejection: neither type nor initializer.
let mutable: @mutable [u8] = view[2..4]; // Rejection under the accepted range rule.
```

No default integer width or float format is added. Unsuffixed literals still
work inside an initializer when a typed operand, cast, parameter, or record
field sets their type (for instance, a call returning `u64` can fix the local's
type even when given `5`). Standalone unsuffixed numbers never become stored
rationals or infer their type from later uses; write a suffix or type
annotation.

The [borrowed range access](../spec/language/expressions.md#borrowed-range-access)
rule stays separate: bare ranges produce shared views when bound to references,
and `@mutable` explicitly asks for a mutable view — a local annotation cannot
trigger a mutable borrow implicitly. This proposal adds no standalone value
type for an unborrowed range place.

## Alternatives and trade-offs

- **Keep every local explicit:** Zero new inference, but keeps repetitive type
  annotations where the initializer already names the type.
- **Infer from later uses or default numeric types:** Shortens more lines, but
  moving or editing later code can silently change a local's type or meaning.
  Rejected here.
- **Infer borrow mode from the destination:** Separate from type inference and
  contradicts the ratified explicit mutable-range rule; do not reopen.

Skipping redundant annotations shortens code, though readers may need to check
a callee's signature to see a local's type. Explicit annotations remain
available whenever clarity or a stricter receiving type matters. This is pure
ergonomics, not new expressive power.

## Ratification and acceptance

The owner decision is whether to adopt this initializer-only rule, including
rejecting standalone unsuffixed numbers. No task is blocked on it, and nothing
should be implemented before ratification.

If accepted, verify matching check, native, and Terminal results for annotated
and inferred byte literals, suffixed numbers, call results, generic
constructions, qualified values, and explicit borrows — including calls taking
unsuffixed numeric arguments, fixed-type mutable locals, and live backing
loans. Reject unresolved generic results, standalone unsuffixed numbers,
untyped uninitialized locals, mismatched reassignments, invalid domain
weakening, implicit mutable ranges, and escaped backing.

Normalize inferred locals to the same typed representation as annotated locals
before freezing, so downstream checking and lowering never gain a second code
path. Migrate one small real machine as a test rather than stripping
annotations repo-wide.
