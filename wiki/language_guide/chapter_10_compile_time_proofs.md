# Chapter 10: Compile-time proofs

A proof in Omega is an ordinary machine: `requires` states the assumptions and
`ensures` states the conclusion.

```omega
machine distinct_indices(i: u64, j: u64)
requires i < j
ensures i != j
{
}
```

The conclusion follows directly from `i < j`; changing it to `i == j` fails at
compile time.

## Using a proof

Call a proof machine to bring its `ensures` into scope. A fact-only call emits
no runtime code:

```omega
machine successor_bound(index: u64, length: u64)
requires index < length
ensures index + 1 <= length
{
}

machine next_index(index: u64, length: u64) -> u64
requires index < length
ensures result <= length
{
    successor_bound(index, length);
    index + 1
}
```

Break harder proofs into small helper machines like this and compose them step
by step.

## Passing a proof to a theorem

A theorem can take another proof as a generic parameter. Name the contract with
a `data` alias and declare the parameter in the header:

```omega
data DistinctIfOrdered = machine(i: u64, j: u64)
    requires i < j
    ensures i != j;

machine use_order<Step: DistinctIfOrdered>(a: u64, b: u64)
requires a < b
ensures a != b
{
    Step(a, b);
}

machine example() {
    use_order::<distinct_indices>(2, 5);
    // use_order(2, 5); // Rejected: missing proof argument.
}
```

`distinct_indices` proves the contract for all ordered pairs, and `Step(a, b)`
applies it at `(a, b)`. See
[logical hypotheses](../spec/proofs/mathematical_bindings.md#logical-hypotheses-and-machine-use).

## Proof by recursion

Induction is a recursive machine with `terminates by`:

```omega
machine countdown(n: u32) -> u32
terminates by n
ensures result == 0
{
    transition n {
        0 -> 0,
        _ -> countdown(n - 1)
    }
}
```

Each recursive step must shrink the measure and satisfy its own requirements.
Unlike runtime code, compile-time proofs may use ranked non-tail recursion.

## Mathematical numbers

Contracts follow the same overflow rules as code. Use `embed` to lift a machine
integer into unbounded math, or use the mathematical types `Nat` and `Int`
directly:

```omega
requires
    embed(left) + embed(right) <= embed(|integer|::max::<i32>())
```

```omega
machine remaining(total: Nat, used: Nat) -> Nat
requires used <= total
{
    total - used
}
```

Subtraction on `Nat` still requires the result to stay nonnegative.

## Referring to the value on entry

`old(place)` refers to the value a place held when the machine started:

```omega
machine increment(value: @mutable u32)
requires $value < 1000
ensures $value == old($value) + 1
{
    $value = $value + 1;
}
```

`old` exists only in contracts and copies nothing at run time.

## Keep evidence without runtime storage

An `[erased]` field carries proof evidence at compile time and disappears from
the compiled program:

```omega
data Certified<T> {
    value: T;
    proof [erased]: Valid<T>;
}
```

Constructing `Certified<T>` requires the evidence, and runtime code cannot
branch on `proof`.

## Equality and identity

`==` runs a type's equality comparison. For mathematical identity—two values
being strictly the same, so one can substitute for the other—import
`foundation.omg` and use `|proof|::Identity`:

```omega
use {omega}/language/core/proof/foundation.omg as proof;

machine add_comm(a: T, b: T)
ensures |proof|::Identity::<T>(add(a, b), add(b, a));
```

Equality and identity differ on floats: `0.0 == -0.0` is true even though the
two values are not identical, and a `NaN` is identical to itself but not `==`
to itself. See [data identity](../spec/proofs/contracts.md#data-identity-in-facts).

## When a proof fails

Check the reported goal against what is actually in scope: a missing `requires`,
a write that invalidated an earlier fact, or a step too big for one jump. Split
hard proofs into smaller helper machines rather than reaching for an assumption;
checked trust boundaries belong only at genuine external seams
([proof admission](../spec/proofs/contracts.md#axioms-and-receiving-policy),
[Chapter 19](chapter_19_capabilities_effects_boundaries.md)).

## Where next

[Chapter 11](chapter_11_invariant_windows.md) covers updating invariants across
multiple writes. Complete rules and mathematical foundations live in
[proof contracts](../spec/proofs/contracts.md),
[mathematical bindings](../spec/proofs/mathematical_bindings.md) and
[quotients](../spec/proofs/quotients.md).
