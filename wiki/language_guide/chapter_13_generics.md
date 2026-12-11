# Chapter 13: Generics

A generic declaration takes parameters in `<>`: types, values, or static code.
Types, `const` values, and code are fixed at compile time, so each combination
compiles to direct code.

## Generic data and aliases

```omega
data Optional<Value> {
    #0 case None;
    #1 case Some(value: Value);
}

data ByteBuffer<const Capacity: u64> = Buffer<u8, Capacity>;
data SmallBytes = ByteBuffer<64>;
```

`Optional` is an ordinary sum, not a built-in; its zero value is `None`. An
alias fixes arguments of an existing type without creating a new one.

## Generic machines

```omega
machine identity<Value>(value: Value) -> Value {
    value
}

let number: u32 = identity::<u32>(42);
```

The compiler infers `Value` when it can; `::<u32>` states it explicitly. A body can
only do with `Value` what its header permits—copying needs `[copy]`:

```omega
machine first_item<Element [copy], const CAPACITY: u64>(buffer: @FixedBuffer<Element, CAPACITY>) -> Element
requires CAPACITY > 0
{
    buffer.items[0]
}
```

Any other operation on `Element` comes from a parameter.

## Passing an implementation or machine

Pass a [trait](chapter_14_traits.md) implementation or a single machine as a
`const` parameter:

```omega
machine sort<Element, const Order: Ranked<Element>>(values: @mutable [Element]) { ... }
sort::<Card, PowerOrder>(@mutable cards);

data CardKey = machine(card: @Card) -> u64;

machine score_card<const Key: CardKey>(card: @Card) -> u64 {
    Key(card)
}
score_card::<power_key>(@card);
```

The caller always names the implementation or machine. Omega never searches for
"the" implementation of a trait, so multiple orderings for `Card` coexist and
every call specializes to a direct call.

Static code parameters all take the form `const Name: Type`:

| Type | Argument |
| --- | --- |
| `CardKey` | Any machine matching the alias's signature and contract. |
| `HookProcedure::call` | A machine bound to that trait requirement ([Chapter 14](chapter_14_traits.md#binding-a-machine-to-a-requirement)). |
| `Ranked<Element>` | An implementation of the trait. |
| `machine` | A forwarded callback whose contract is inferred from its callee. |

## Compile-time and runtime value parameters

A `const` parameter is known at compile time and can size storage;
`FixedBuffer<u8, 16>` and `FixedBuffer<u8, 32>` are distinct types. Without
`const`, a value parameter may come from run time, tying types and contracts
together without compiling one copy per value:

```omega
data FixedBuffer<Element, const CAPACITY: u64> {
    items: [Element; CAPACITY];
}

data Index<Limit: u32>
requires value < Limit
{
    value: u32;
}
```

Use `const` when the value sizes storage, and a plain value parameter
otherwise.

## Restricting a type parameter

```omega
requires Value == u16 || Value == u32 || Value == u64
```

`Value` must be one of those exact types. Operations common to all of them work
directly; branching on `Value == u32` unlocks `u32`-specific operations inside that
branch.

## Static or runtime?

Type, `const`, and code parameters are resolved at compile time, giving direct
calls at the cost of one copy per combination. To choose behavior at run time
with one copy of the code, store machines in a record instead
([Chapter 14](chapter_14_traits.md#dispatch)).

For proved index compatibility, structural type equations, and nested generic
callables, see [generics](../spec/language/generics.md).
