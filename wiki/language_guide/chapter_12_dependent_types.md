# Chapter 12: Dependent types

A contract can relate one runtime value to another—an index to a length, or a
count to a buffer size stored beside it. That is all "dependent" means in Omega.

## Between parameters

```omega
machine get(items: @[u8], index: u64) -> u8
requires index < items.length
{
    items[index]
}
```

The caller proves `index < items.length` (usually with a branch), and the body
indexes without another check.

## Between fields

```omega
data MemoryMap
requires
    embed(count) * embed(stride) <= embed(length),
    stride >= 40,
    length <= 4096
{
    buffer: [u8; 4096];
    length: u32;
    stride: u32;
    count: u32;
}
```

Every `MemoryMap` satisfies all three lines; `embed` checks the product in
unbounded math so the invariant itself cannot overflow.

Zero is not a valid `MemoryMap` because `stride >= 40` fails. When you need an
empty slot, model it with a sum:

```omega
data Player requires health in 1..=100 { health: i32; }

data PlayerSlot {
    case Empty;
    case Filled(player: Player);
}

data Team { roster: [PlayerSlot; 8]; }
```

A zeroed `Team` starts as eight `Empty` slots and never holds an invalid
`Player`.

## Static and runtime dimensions

Use `const` parameters when sizes are known at compile time
([Chapter 13](chapter_13_generics.md)):

```omega
data Matrix<const ROWS: u64, const COLUMNS: u64> { cells: [f64; ROWS * COLUMNS]; }
```

For runtime dimensions, relate coordinates to extent in `requires`:

```omega
machine pixel(pixels: @[u8], width: u32, height: u32, column: u32, row: u32) -> u8
requires width in 1..=1024
requires height in 1..=1024
requires column < width && row < height
requires pixels.length == width * height
{
    pixels[row * width + column]
}
```

The size bounds prevent `row * width + column` from overflowing `u32`, and the coordinate
bounds prove it lands inside `pixels`.

## Facts across calls

A call invalidates facts only for storage it may write. When the callee's body
is visible, the compiler tracks which fields it writes:

```omega
public machine set_time(entry: @mutable Entry, time: u64) {
    entry.at = time;
}

set_time(@mutable entry, 5);
use(entry.owner); // Facts about entry.owner survive the call.
```

For an opaque call (a boundary operation or callback), the compiler assumes any
mutable borrow passed in may change. Preserve facts by lending only the needed
field (`@mutable entry.at`) or adding `ensures entry.owner == old(entry.owner)`.

## Loops that carry a bound

Each step of a recursive loop re-establishes the next step's `requires`:

```omega
machine clear(buffer: @mutable [u8], remaining: u64)
requires remaining <= buffer.length
terminates by remaining
{
    transition remaining == 0 {
        true -> {},
        false -> step(buffer, remaining)
    }

    machine step(buffer: @mutable [u8], remaining: u64)
    requires remaining > 0 && remaining <= buffer.length
    terminates by remaining
    {
        buffer[remaining - 1] = 0;
        transition { _ -> clear(buffer, remaining - 1) }
    }
}
```

Start with `clear(buffer, buffer.length)`. In `step`, `remaining > 0` proves `remaining - 1` is
in bounds and re-establishes `remaining <= buffer.length` for the next step.

## Where next

[Chapter 13](chapter_13_generics.md) covers generics and `const` parameters.
Complete rules live in
[dependent values](../spec/language/dependent_values.md).
