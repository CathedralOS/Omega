# Chapter 9: Proof obligations

Any operation that could fail—an addition that could overflow, an index that
could go out of bounds, or a call with a `requires`—creates a proof obligation.
The compiler must prove each obligation from what is known at that point, or it
rejects the program.

## An obligation and its proof

```omega
machine increment(value: u32) -> u32
requires value < 100
ensures result <= 100
{
    value + 1
}
```

Here `value + 1` must fit in `u32` and `result <= 100` must hold. Both follow
from `value < 100`; remove the `requires` and the compiler rejects the machine.
An `ensures` is always checked against the body, never assumed.

## What is always proved for you

Every Omega compiler automatically proves chains of comparisons and arithmetic
whose operand bounds prevent overflow:

```omega
machine get(items: @[u8], index: u64, limit: u64) -> u8
requires index < limit
requires limit <= items.length
{
    items[index]         // index < limit <= items.length
}

machine area(count: u32, size: u32) -> u32
requires count <= 1000
requires size <= 1000
{
    count * size         // at most 1,000,000
}
```

See [required automatic discharge](../spec/proofs/contracts.md#required-automatic-discharge)
for the exact automatic baseline.

## When the compiler cannot see it

If the compiler cannot prove an obligation, it rejects the program and names the
unproved goal. You have four fixes:

1. **Branch on it.** Test the condition and handle both arms.
2. **Require it.** Push the condition onto the caller with `requires`.
3. **Prove it.** Call a helper proof machine ([Chapter 10](chapter_10_compile_time_proofs.md)).
4. **Change the operation.** Use `+!` to trap, `+|` to clamp, or `+%` to wrap
   ([Chapter 5](chapter_5_expressions_evaluation.md#integer-arithmetic)).

## Impossible branches

```omega
machine clamp_small(count: u32) -> u32
requires count >= 10
{
    transition count < 5 {
        true -> 0,            // Unreachable: contradicts count >= 10 (warning).
        false -> count
    }
}
```

When a branch contradicts what is already proved, the compiler closes it and
warns that it is unreachable.

## Termination

Every machine in Omega guarantees termination by default. Non-recursive machines
satisfy it automatically as long as everything they call terminates.

A recursive or cyclic machine must name a quantity that shrinks on every step
with `terminates by`:

```omega
machine countdown(remaining: u32)
terminates by remaining
{
    transition remaining == 0 {
        true -> {},
        false -> countdown(remaining - 1)
    }
}
```

Remove `terminates by remaining`—or pass `remaining` unchanged—and the compiler
rejects the machine. A machine meant to run forever, such as a server loop,
opts out explicitly with `terminates?`:

```omega
machine serve() terminates? {
    // Unranked loops and calls to other `terminates?` machines are allowed here.
}
```

Termination promises that the machine finishes, not how fast it runs. Mutually
recursive machines and computed ranks also use `terminates by`; see
[ranking](../spec/language/termination.md#ranking) and
[termination](../spec/language/termination.md).

## Where next

[Chapter 10](chapter_10_compile_time_proofs.md) shows how to write compile-time
proofs, and [Chapter 11](chapter_11_invariant_windows.md) covers multi-write
invariant updates. Full rules live in
[proof contracts](../spec/proofs/contracts.md) and
[termination](../spec/language/termination.md).
