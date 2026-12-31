# Chapter 1: Data, values, and literals

An Omega program is `data` plus machines that work on it. This chapter covers
records, sums, locals, constants, and byte strings.

## Hello world

```omega
use {system}/console/console.omg;
use {omega}/language/core/authority/process_authority.omg as process;

public machine start()
reaches |process|::StandardOutput
{
    |console|::Console::write_line("Hello, Omega.");
}
```

`start` imports the console from `system` and declares that it reaches
`StandardOutput`. A project's `build.omg` wires up the `system` dependency,
grants that service, and picks the target entry. See
[Installation](../installation.md#build-a-native-program) and
[Chapter 19](chapter_19_capabilities_effects_boundaries.md).

## Records

A record groups named fields:

```omega
data Player {
    name: [u8; 64];
    health: i32;
    armor: i32;
}

machine take_damage(player: @mutable Player, amount: i32)
requires amount >= 0
requires player.health >= amount
{
    player.health = player.health - amount;
}
```

Data has no methods; pass the value to a machine (`take_damage(@mutable player, 4)`).
The two `requires` lines prove the subtraction fits ([Chapter 7](chapter_7_types_constraints_invariants.md)).

## Building a record

A record literal names every field. End with `..` to zero-fill the rest:

```omega
data Options {
    timeout_ms: u32;
    retries: u32;
}

let exact: Options = Options { timeout_ms: 1000, retries: 0 };
let defaults: Options = Options { timeout_ms: 1000, .. };
let forgotten: Options = Options { timeout_ms: 1000 }; // Rejected.
```

Adding a field later breaks `exact` until you update it, while `defaults` fills
the new field with zero. If zero is invalid for an omitted field, supply it
explicitly (or assign it on a `mutable` before reading the value). There are
no per-field defaults; use a constructor machine for non-zero defaults.

## Sums

A sum holds one of several named cases, each with an optional payload:

```omega
data Direction {
    case North;
    case South;
}

data Command {
    case Quit;
    case Move(direction: Direction);
    case Say(text: [u8; 256]);
}

let quit: Command = Command::Quit;
let step: Command = Command::Move { direction: Direction::North };
```

Always qualify a case with its type (`Command::Quit`, not `Quit`).

## Fields beside cases

A `data` type is either a record or a sum. To pair shared fields with
alternatives, hold a sum in a field:

```omega
data RoomEvent {
    consumed: bool8;

    found: data Found {
        case Nothing;
        case Treasure(gold: u32);
    };
}

let event: RoomEvent = RoomEvent {
    consumed: true,
    found: RoomEvent::Found::Treasure { gold: 5 },
};
```

Writing `data Found { ... }` inline declares the field and the nested sum type
`RoomEvent::Found` together. Reading `gold` requires matching `event.found`
first ([Chapter 6](chapter_6_pattern_matching_dispatch.md#data-and-case-patterns)).

## Equality and membership

`==` compares two values; `in` tests whether a value belongs to a case or
[domain](chapter_8_domains.md):

```omega
let quit: bool8 = command == Command::Quit;
let moving: bool8 = command in Command::Move;
let interactive: bool8 = command in Command::Move | Command::Say;
```

Use `in` for payload-carrying cases because `Command::Move` names a set of
values, not a single value. `==` is built in for scalars and payload-free sums;
other types [declare it](chapter_14_traits.md#synthesized-core-traits).

## Constraints on individual cases

A `requires` clause on `data` applies to every value of that type. Putting a
case check on the left of `&&` lets the right side inspect that case's payload:

```omega
data Interval
    requires (self in Interval::Empty)
       || ((self in Interval::Range) && self.low <= self.high)
{
    case Empty;
    case Range(low: u64, high: u64);
}
```

Building a `Range` must prove `low <= high`, and matching a `Range` gives that fact
back inside the match arm. Case constraints can also relate cases to generic
type parameters; see
[case constraints](../spec/language/data_and_literals.md#case-constraints).

## Locals and integers

```omega
let amount: i32 = 4;
let next_health: i32 = player.health - amount;
```

Every `let` binding states its type explicitly and uses a fresh name—shadowing
an in-scope parameter or local is rejected
([local type annotations](../spec/language/ownership.md#local-type-annotations)).

Built-in integers have explicit widths (`u8`, `i32`, `u64`, or any `u<WIDTH>`/`i<WIDTH>`),
while bare `u` and `i` are unbounded integers. See
[integer widths](../spec/language/numeric_values.md#width-indexed-integers).

Use `bool` for a predicate result or local truth value. It is unsized.
Choose a width for a stored field, array element or foreign call. Use
`bool8` for a byte or `bool1` for a single bit in a packed layout.
An array does not pack itself.

```omega
let healthy: bool = next_health > 5;
let enabled: bool8 = healthy as bool8;
let visible: bool1 = enabled && next_health < 100;
```

The local tells the comparison or logical expression which type to produce.
An explicit cast preserves truth. Reading a `bool8` byte of `0x80` as
`bool` yields true. Storing that truth back as `bool8` writes `0x01`.
The same comparison used directly as a guard needs no stored result.
In generic code, write `bool<Width>` for a positive static width.
See [Boolean widths](../spec/language/numeric_values.md#width-indexed-booleans).

## Constants and byte strings

```omega
public const PAGE_SIZE: u64 = 4096;
let greeting: @[u8] = "Hello, Omega.";
public const DLL_NAME: [u8; 12] = "kernel32.dll";
```

A `const` is a compile-time value (scalar, array, or record)
([constants](../spec/language/constants.md)). A quoted literal is a byte slice
`@[u8]`, or copies into an exact-length `[u8; LENGTH]`. Escapes are `\n`, `\0`,
`\xNN`, `\"`, and `\\`. Text validation is explicit—for example `"hi" as +Utf8`
([Chapter 8](chapter_8_domains.md)).

## Where next

[Chapter 2](chapter_2_ownership_borrowing_moves.md) covers ownership and
borrowing. See [data and literals](../spec/language/data_and_literals.md) for
the full rules, and
[Chapter 20](chapter_20_memory_layout_abi.md#relationship-to-serialized-bytes)
for stable `#<id>` serialization member numbers.
