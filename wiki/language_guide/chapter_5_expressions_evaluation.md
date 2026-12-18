# Chapter 5: Expressions and evaluation

This chapter covers literals, calls, operators, indexing, and arithmetic.
Unlike most systems languages, Omega requires integer math to be proved not to
overflow—or for you to state the overflow policy explicitly.

## Literals and evaluation order

```omega
let count: i32 = 3i32;
let ratio: f64 = 3.0f64;
let proof_count: Nat = 3;
```

A suffix fixes the type; without one, a literal takes its type from context.
`Nat`, `Int`, and `Real` are mathematical proof types.

Arguments, operands, and record fields evaluate left to right, once each; `&&`
and `||` short-circuit. Assignment evaluates its destination before its
right-hand side (`values[index] = next(@mutable index)` stores at the original `index`).

## Calls

A dot selects a field; it never calls anything. Calls that may wait carry
`suspend`, `block`, or `suspend block`, and a `suspend` call binds its result
before use:

```omega
let command: Command = |parser|::resolve(@parser, @line);
let next: u64 = suspends? Source::next(@mutable source);
```

## Operators

An operator is a regular machine declared with its token:

```omega
public machine + add(left: Vec2, right: Vec2) -> Vec2 {
    add_vectors(left, right)
}

machine == equals(left: @Vec2, right: @Vec2) -> bool8 {
    equal_vectors(left, right)
}
```

The type's owner declares its operators, so unrelated imports cannot change
what `+` means. Generic code gets operators through traits
([Chapter 14](chapter_14_traits.md#operator-requirements)).

## Arrays, slices, and indexing

```omega
let fixed: [Item; 4];
let view: @[Item] = @fixed[..];
let middle: @mutable [u8] = @mutable bytes[2..4];
```

`[Element; LENGTH]` owns a fixed array; `@fixed[..]` or `@mutable fixed[..]` borrows a
slice (`@[Element]` or `@mutable [Element]`, with `.length`). Ranges are `start..end`, `start..=end`,
`start..`, `..end`, and `..`
([views of a fixed array](../spec/language/expressions.md#views-of-a-fixed-array)).

Every index must be proved in bounds—there is no fallback runtime check:

```omega
machine read_at(items: @[u8], index: u64) -> u8
requires index < items.length
{
    items[index]
}
```

Custom types support indexing by declaring `machine [] at(buffer: @Buffer, index: u64) -> u8`.

## Integer arithmetic

By default every integer operation must be proved to fit its type—no implicit
widening and no silent wraparound:

```omega
machine total(count: u32, size: u32) -> u32
requires count <= 1000
requires size <= 1000
{
    count * size // proved <= 1,000,000
}
```

Add a suffix on `+`, `-`, `*`, `/`, `%`, `<<`, or `>>` to choose an explicit
overflow policy (division by zero still must be ruled out):

```omega
let next: u64 = cursor +! width; // ! trap on overflow
let mixed: u32 = hash *% 31;     // % wrap modulo width
let raised: u8 = level +| step;  // | clamp to type bounds
```

For values that always follow one policy, put the policy [domain](chapter_8_domains.md)
in the type (`Wrapping`, `Saturating`, or `Trapping`):

```omega
let state: u32 in Wrapping = seed as +Wrapping;
let next: u32 in Wrapping = state * state; // wraps without a suffix
let plain: u32 = next as -Wrapping;
```

See [policy domains](../spec/language/numeric_values.md#policy-domains).

## Exact literals and comparisons

Integer comparisons compare true mathematical values across widths and signs
with no conversion (`-1i32 < 10u64` is `true`).

Unsuffixed constant expressions use exact math, including exact `/` division;
`as` converts only when the exact result fits without rounding or truncation:

```omega
let typed: i32 = 7i32 / 2 * 2;                          // 6 (integer division)
let exact: i32 = (7 / 2 * 2) as i32;                    // 7 (exact math, then convert)
let bad: i32 = (7 / 2) as i32;                          // Rejected: 3.5 is not an integer.
let duration_ms: u32 = ((1 / 3 + 1 / 6) * 1000) as u32; // 500
```

Use `embed(...)` to cross from machine integers into proof math
([unbounded integers and conversions](../spec/language/numeric_values.md#unbounded-computational-integers)).

## Conversions and floats

Lossy conversions are named for their destination, and the target type selects
the overflow policy:

```omega
let exact: i32 = I32::from_f64(value);                 // must prove in range
let checked: i32 in Trapping = I32::from_f64(value);   // traps if out of range
let clamped: i32 in Saturating = I32::from_f64(value); // clamps; NaN -> 0
```

`f32` and `f64` are IEEE binary32/64. Plain floats may be NaN or infinite;
`Finite` rules both out, and sorting asks for a total order explicitly
(`sort_by::<F64::TotalOrder>(@mutable samples)`):

```omega
data Particle {
    position_x: f64;
    speed: f64 in Finite;
    mass: f64 in Finite & Positive;
}
```

A `{ ... }` block scopes its locals and cleans them up at the closing brace.

## Where next

[Chapter 6](chapter_6_pattern_matching_dispatch.md) covers `match`. Complete
rules: [expressions](../spec/language/expressions.md) and
[numeric values](../spec/language/numeric_values.md).
