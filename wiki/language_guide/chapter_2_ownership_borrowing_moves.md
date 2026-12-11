# Chapter 2: Ownership, borrowing, and moves

Every value has one owner, which can move it or lend it out. If you know Rust,
the main additions here are write-only borrows (`@write`) and `[linear]` values
that must be explicitly finished.

## Moving and copying

```omega
machine repair_inventory(system: @mutable InventorySystem, replacement: Inventory) {
    system.inventory = move replacement;
}
```

After `move replacement`, `replacement` is gone, and the old `system.inventory`
is cleaned up as part of the assignment. Scalars and other `[copy]` types copy
instead of moving, so the original stays usable.

| Type is | You may |
| --- | --- |
| `[copy]` | Copy and discard it freely. |
| Ordinary owned data | Move it; it is cleaned up when its owner ends. |
| `[linear]` | Hand it on or consume it exactly once (e.g., a task handle or transaction). |

See [Chapter 17](chapter_17_drops_and_cleanup.md) for cleanup and
[Chapter 18](chapter_18_concurrency.md) for task handles.

## Three kinds of borrow

- **Shared (`@Value`)** lets any number of readers inspect a value while blocking
  writes. Use `$` to read the value behind a reference:

```omega
machine take(byte: u8) -> u8 { byte }
machine read(view: @u8) -> u8 { take($view) }
```

- **Mutable (`@mutable Value`)** gives exclusive read/write access—no other route
  may read or write that place while the borrow is live:

```omega
machine heal(player: @mutable Player, amount: i32)
requires player.health in 0..=100
requires amount in 0..=100
{
    player.health += amount;
}
```

  To modify an owned local or lend it as `@mutable`/`@write`, declare it
  `mutable`. A non-mutable local holding an `@mutable` reference can still
  write through that reference
  ([owned-local mutability](../spec/language/ownership.md#owned-local-mutability)).

- **Write-only (`@write Value`)** lets a callee overwrite without reading existing
  contents (it can still read a slice's `.length`, but cannot load elements or
  use `+=`):

```omega
machine fill(destination: @write [u8])
requires destination.length > 0
{
    destination[0] = 42;
}

fill(@write buffer[..]);
```

  An `@mutable` borrow can narrow to `@write`, but not the reverse.

## Disjoint borrows and borrow lifetimes

```omega
machine clear_first(items: @mutable [u8])
requires items.length > 0
{
    let first: @mutable u8 = @mutable items[0];
    $first = 0;
    // The borrow of items[0] ends after its last use above.
    items[0] = 1;
}
```

A borrow ends at its last use, not at the closing brace. While a view is still
used later, conflicting writes to the borrowed storage are rejected.

Two mutable borrows into the same collection can coexist when the compiler can
prove they do not overlap:

```omega
let left: @mutable [i32] = @mutable items[start..midpoint];
let right: @mutable [i32] = @mutable items[midpoint..end];

let first_slot: @mutable i32 = @mutable items[first_index];
let second_slot: @mutable i32 = @mutable items[second_index]; // requires first_index != second_index
```

Borrows lock onto their storage when created—changing `first_index` later does not move `first_slot`.

## Taking a field out temporarily

```omega
machine rearrange_inventory(system: @mutable InventorySystem) {
    let inventory: Inventory = system.inventory;
    // system.inventory is empty here and cannot be read.
    system.inventory = move inventory;
}
```

With `@mutable` access you can move a field out, work on it, and put a value
back before returning. For multi-step repairs, see
[Chapter 11](chapter_11_invariant_windows.md).

## Lifetimes

When a machine takes multiple references and returns one, a lifetime parameter
names which input the result borrows from (omit it when there is only one
reference input):

```omega
machine header<'buffer>(
    buffer: @'buffer [u8], scratch: @mutable [u8]
) -> @'buffer [u8] {
    buffer
}
```

Data holding references carries lifetimes the same way, enabling zero-copy
views:

```omega
data ChatMessage<'buffer> {
    sender_id: i64;
    body: @'buffer [u8];
}
```

A `ChatMessage` keeps its buffer borrowed for as long as the message lives.
Quoted string literals live in the program image, so a machine can return
`@[u8]` without borrowing any input. See
[lifetimes](../spec/language/lifetimes.md).

## Where next

[Chapter 3](chapter_3_machines.md) covers machines. The complete rules are in
[ownership](../spec/language/ownership.md), and externally mutable hardware
memory is in
[Chapter 20](chapter_20_memory_layout_abi.md#access-policies-and-externally-mutable-memory).
