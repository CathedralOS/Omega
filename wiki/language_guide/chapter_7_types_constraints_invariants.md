# Chapter 7: Contracts and flow facts

`requires` states what a caller must prove before a call; `ensures` states what
the machine guarantees on return. The compiler checks both at compile time from
types, branches and earlier calls—a failed check is a compile error, never a
hidden runtime check.

## Requirements and guarantees

```omega
data Body {
    mass: i32;
}

machine set_mass(body: @mutable Body, mass: i32)
requires mass in 1..=100
ensures body.mass in 1..=100
{
    body.mass = mass;
}

// set_mass(@mutable body, 50);  // OK: 50 is in 1..=100.
// set_mass(@mutable body, 0);   // Rejected: 0 is out of range.
```

The caller proves `mass` is in range. The assignment carries that fact to
`body.mass`, proving `ensures`. For machines that return a value, `ensures`
names the return value `result`.

## Invariants on data

A `requires` on a `data` declaration holds for every value of that type:

```omega
data Player
requires health in 0..=100
{
    health: i32;
}
```

Any code receiving a `Player` may rely on `health in 0..=100`, and any code
modifying `health` must leave it true.

## Fact propagation

Each branch adds what its condition proved:

```omega
machine take_damage(player: @mutable Player, amount: i32)
requires amount in 0..=100
ensures player.health in 0..=100
{
    let next: i32 = player.health - amount;
    transition next < 0 {
        true -> floored(player),
        false -> settle(player, next)
    }

    machine floored(player: @mutable Player) {
        player.health = 0;
    }

    machine settle(player: @mutable Player, next: i32)
    requires next in 0..=100
    {
        player.health = next;
    }
}
```

Both operands are in `0..=100`, so `player.health - amount` fits. The `false`
arm adds `next >= 0`, which proves `settle`'s requirement.

A copy keeps its facts when the original changes, while facts about storage end
when that storage is written:

```omega
mutable current: u32 = 10;
let saved: u32 = current;
current = 20;
// saved is still 10; old facts about current no longer hold.
```

After a call, you gain its `ensures` and keep facts about storage it did not
write ([Chapter 12](chapter_12_dependent_types.md#facts-across-calls)).

## Type properties

A bracket list after a type name states how values may be handled:

```omega
data Point [copy] {
    x_coordinate: i32;
    y_coordinate: i32;
}
```

| Property | Meaning |
| --- | --- |
| `[copy]` | Values can be duplicated. Every field must be `[copy]`. |
| `[linear]` | Each value must be passed on or consumed exactly once. |

A field marked `[erased]` exists only for compile-time checking and takes no
runtime storage
([Chapter 10](chapter_10_compile_time_proofs.md#keep-evidence-without-runtime-storage)):

```omega
data Certified<Value> {
    value: Value;
    proof [erased]: Valid<Value>;
}
```

## Where next

[Chapter 8](chapter_8_domains.md) puts facts into named types so you prove them
once. Complete rules live in
[contracts](../spec/language/state_contracts.md),
[dependent values](../spec/language/dependent_values.md) and
[property declarations](../spec/language/ownership.md#property-declarations).
