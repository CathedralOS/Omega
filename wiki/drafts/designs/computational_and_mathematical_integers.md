# Unbounded integer computation and exact mathematical division

Ratified 2026-11-11. Integer code can use unbounded `i` and `u` without picking
a fixed width, while `embed` enters exact mathematical arithmetic. Mathematical
division returns a rational; integer quotient stays explicitly available. Rules
live in [numeric values](../../spec/language/numeric_values.md#unbounded-computational-integers)
and [proof correspondence](../../spec/proofs/contracts.md#total-arithmetic).

Named decisions: `unbounded-computational-integers`,
`mathematical-exact-division`, and `explicit-landing-proof-int-peer`. This note
tracks the remaining migration and acceptance for **OPERATOR-MACHINE-SUPPLY**
in [TASKS.md](../../../TASKS.md). It claims neither compiler support, fresh
fixture results, nor unrestricted runtime big integers. Examples specify
required behavior and have not been executed.

## Arithmetic choices

`i` holds every signed integer and `u` holds every nonnegative integer. Their
`/` gives integer quotient and `%` gives the matching remainder. Both are
concrete types with exact operations, not finite-width variables waiting on
inference. Arithmetic stays on one type unless converted explicitly; generic
code uses untyped literals rather than `7u`.

The three transitions do different jobs:

```text
(7i32 as i) / 2i           = 3i     remove the finite range restriction
embed(7i32) / 2            = 7/2    request exact mathematical division
embed(7i / 2i)             = 3      project the quotient already computed
```

Embedding needs no intermediate `i` or `u` step. Embedding an unsigned value
returns mathematical `Int` with a nonnegativity fact, so later mathematical
subtraction can still go negative. Mathematical `/` accepts integer and
rational operands via checked exact inclusions, and anonymous operands as exact
rationals, always returning `Rat`.

```text
embed(7i) / 0.5            : Rat, value 14
embed(6i) / 2             : Rat, value 3
embed(7i) / (1 / 2 * 4)   : Rat, value 7/2
```

Typed rationals never revert to anonymous during simplification. Narrowing a
rational for an integer-only use must be explicit and prove the value is whole.
This decision does not approve automatic promotion across every mathematical
operator, argument, field, or branch join.

## Landing and conversion

Computational `as i` and `as u` preserve exact values, checking nonnegativity
or finite destination bounds where required. They never divide, truncate, or
run overflow policies. The [whole-expression acknowledgment](../../spec/language/numeric_values.md#fractional-intermediate-diagnostics)
applies whenever an anonymous expression with fractional intermediates lands in
a computational integer, including `i` and `u`.

```text
(5 / 2) * 2 at an implicit i/u destination       reject: acknowledgment required
((5 / 2) * 2) as i                             accept 5i
(5i / 2i) * 2i                                accept 4i
(5 / 2) as i                                  reject: nonintegral final value
(5 / 2) * 2 at mathematical Int/Nat            accept 5 without acknowledgment
0u - 1u                                       reject: negative u result
(0u as i) - (1u as i)                          accept -1i
7i + 2u                                       reject without explicit conversion
```

Arithmetic facts can discharge conversion checks, never silently change an
already-typed value's type. Computational comparisons compare exact values
across widths and signedness, while arithmetic requires an explicit common
type. Crossings between computational and mathematical domains use `embed`,
including comparisons; no general mathematical-to-computational conversion is
approved here.

## Proof migration

The computational division bridge uses named integer quotient:

```text
embed(dividend / divisor) == integer::quotient(embed(dividend), embed(divisor))
```

It never equates that result with rational `embed(a) / embed(b)`. Keep the
source primitive's formation and range obligations and apply its chosen
overflow policy to the integer result. Signed quotient of `-7` by `2` is `-3`
with remainder `-1`. Named quotient and remainder are checked mathematical
operations, not trusted facts guessed from helper names.

`tests/omega/pass/proofs/proof_integer_quotient_remainder` is the main
migration test. Preserve each theorem's intent by calling named quotient
instead of weakening a bound or accepting a false rational claim:

- The old check `embed(7i32) / (1 / 2 * 4) == 3` is now false: rational
  division gives `7/2`, while named quotient gives `3`.
- The bound `embed(value) / 2 <= 4` for `0 <= value <= 9` needs named quotient,
  since rational division reaches `9/2`.
- Dividing `2*A + 1` by `2` needs named quotient to yield `A`; exact division
  gives `A + 1/2`.
- `%` stays integer remainder. Its anonymous whole-number operand needs no
  mathematical acknowledgment even with fractional history.

Folding, source checking, evaluation, lowering, and artifact loading must keep
the chosen operation and result type. Old quotient encodings must never
silently turn into rational division; retire or rebuild incompatible artifacts
under normal admission rules without a legacy compatibility layer.

## Delivery checks

- Static constants, symbolic inputs, and generic code share the same rules; a
  literal-only shortcut does not implement mathematical division.
- `i`/`u` stay concrete across fields, parameters, results, constants, joins,
  and specialization; expected types never reinterpret typed suffixes.
- Same-type arithmetic, exact cross-width comparisons, and explicit conversions
  cover signedness, negative-to-unsigned rejection, finite narrowing, values
  beyond 128 bits, and unsigned subtraction or negation checks.
- Mathematical division by integer or fractional anonymous operands succeeds
  when defined and always returns `Rat`, even for whole results.
- Integer-only uses reject implicit narrowing of typed rationals. Mathematical
  landing checks final integrality; computational landing keeps
  fractional-history acknowledgment and existing fixed-width controls.
- Zero divisors reject before cancellation, zero multiplication, or casts can
  hide them. No conclusion or pending constraint justifies its own formation.
- Quotient/remainder sign tests and the source-policy bridge stay valid for
  Exact, Wrapping, Saturating, and normal-return Trapping modes.
- Checked rational inclusions and operation links survive publication without
  trusting type names, internal payloads, or unchecked `IntPair` conversions.
  Positive tests and negative twins run on Psi and native targets wherever an
  executable lowering exists.
- Unsupported runtime or word-width-dependent uses reject instead of picking a
  hidden finite width, modulus, float approximation, or resource behavior.

## Separate decisions

This decision does not pick runtime big-integer or rational storage,
allocation, copying, cleanup, failure handling, or ABI. Executable uses need an
admitted lowering and resource/effect contract. A compiler may store values
with proved finite bounds in finite storage without changing the source domain.

[Arbitrary finite widths and carrier-family constraints](../../spec/language/numeric_values.md#width-indexed-integers)
were ratified separately on 2026-11-13 under `WIDTH-INDEXED-INTEGERS` and
`INTEGER-CARRIER-FAMILY-CONSTRAINTS`. Unbounded bitwise/shift ops, broad
mathematical promotion, and the full rational representation and conversion API
remain separate work. Unsupported combinations reject until specified. The
rational requirement is an exact, source-visible, checked `Rat` interface, not
implicit approval of any specific internal layout.
