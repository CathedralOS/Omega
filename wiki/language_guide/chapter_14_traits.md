# Chapter 14: Traits and runtime machine values

A trait declares named machine requirements (and optionally fields and
constraints). An implementation is a named record that supplies them.

## A trait and an implementation

```omega
public data Card { power: u32; cost: u32; }

public trait Ranked<T> {
    machine before(card: @T, other: @T) -> bool;
}

public PowerOrder satisfies Ranked<Card> {
    machine before(card: @Card, other: @Card) -> bool { card.power < other.power }
}

CostOrder satisfies Ranked<Card> {
    machine before(card: @Card, other: @Card) -> bool { card.cost < other.cost }
}
```

Each implementation has its own name, and the target type is an ordinary trait
parameter—there is no `impl Trait for Type` and no `Self`. Related types are
just extra trait parameters, such as `trait WireEncodable<Value, Message>`.

## Using an implementation

```omega
machine comes_first<T, const Order: Ranked<T>>(left: @T, right: @T) -> bool {
    Order::before(left, right)
}

let by_power: bool = comes_first::<Card, PowerOrder>(@left, @right);
let by_cost: bool = comes_first::<Card, CostOrder>(@left, @right);
```

The caller names the implementation explicitly, and each call compiles to a
direct call.

## Defaults and supertraits

A trait machine with a body is a default; implementations may omit it. A trait
can require another trait with `: Other<T>` (or `requires Other<T>;`):

```omega
trait Resettable<T> {
    machine set(counter: @mutable T, value: i32);
    machine reset(counter: @mutable T) { Resettable::set(counter, 0); }
}

trait ManagedCounter<T>: Resettable<T> {
    machine increment(counter: @mutable T);
}
```

Traits may also hold ordinary fields and `requires` clauses; see
[conformances](../spec/language/conformances.md) for record identity,
inheritance, and transport rules.

## Wire protocols

Wire formats are ordinary numbered `data` schemas paired with a selected codec
implementation—there is no built-in serialization magic. An implementation can
plug in existing machines directly with `Trait::member = machine;`:

```omega
public data PlayerMessage {
    #1 name: Text;
    #2 health: u32;
}

trait Codec<T> {
    machine encode(value: @T, out: @mutable [u8]) -> u64 reaches none;
    machine decode(input: @[u8], out: @mutable T) -> bool reaches none;
}

WireCodec satisfies Codec<PlayerMessage> {
    Codec::encode = |lib_a|::encode;
    Codec::decode = |lib_b|::decode;
}
```

Stable `#N` field and case tags identify members across versions, while the
chosen codec defines the byte layout and compatibility rules. See
[codecs](../spec/layouts/codecs.md).

## Versioned data

Long-lived state evolves through immutable historical `data` shapes and checked
conversion machines—never a hidden migration runtime. Keep old shapes as plain
`data`, write a checked machine that transforms old state (plus any captured
context) into the new shape, and swap providers only after conversion succeeds.
See [component publication](../spec/build/component_publication.md).

## Operator requirements

A trait can require an operator so generic code can write `<` directly:

```omega
trait Ordered<T> {
    machine < before(left: T, right: T) -> bool;
}

Ascending satisfies Ordered<Card> {
    machine before(left: Card, right: Card) -> bool { left.power < right.power }
}

machine choose<Element, const Order: Ordered<Element>>(left: Element, right: Element) -> bool {
    left < right
}
```

Outside generic code, bind an operator with a free or module-qualified machine
(never a data type, because data is not a code namespace):

```omega
machine < card_less_by_power(left: Card, right: Card) -> bool {
    PowerOrder::before(@left, @right)
}
```

## Binding a machine to a requirement

When a generic asks for a single trait requirement, matching the signature is
not enough—the machine must be explicitly bound with `satisfies`:

```omega
trait Tidy<T> { machine clear(item: @mutable T); }
machine tidy<T, const F: Tidy<T>::clear>(item: @mutable T) { F(item); }

machine zero(item: @mutable u32) { item = 0; }                       // unbound
machine wipe(item: @mutable u32) satisfies Tidy<u32>::clear { ... }  // bound at declaration
const zero_tidy = (zero satisfies Tidy<u32>::clear);                 // bound by expression

tidy::<u32, wipe>(@mutable x);       // accepted
tidy::<u32, zero_tidy>(@mutable x);  // accepted
tidy::<u32, zero>(@mutable x);       // Rejected: zero is not bound.
```

See [binding](../spec/language/conformances.md#binding-a-machine-to-a-requirement).

## Dispatch

To choose behavior at run time, pass or store a trait record or machine value.
Any runtime callable must declare a finite `reaches` ceiling (such as
`reaches none`); omitting `suspends?`, `blocks?`, `crashes?`, or `terminates?`
means it never waits, never crashes, and terminates.

Because `Codec` above writes `reaches none`, the same trait works both
statically and dynamically:

```omega
machine save_static<T, const Format: Codec<T>>(value: @T, out: @mutable [u8]) -> u64 {
    Format::encode(value, out)      // direct call
}

machine save_dynamic<T>(format: @Codec<T>, value: @T, out: @mutable [u8]) -> u64 {
    (format.encode)(value, out)     // indirect call through record
}
```

A non-boundary trait requirement that omits `reaches` defers to the chosen
implementation and works only statically. See
[open callable contracts](../spec/language/effects.md#open-callable-contracts)
and [Chapter 19](chapter_19_capabilities_effects_boundaries.md).

### Different state types in one container

A `some S` parameter lets each element pair its own state type with a matching
machine, replacing trait objects and closures:

```omega
data ReadInto<S> = machine(state: @mutable S, output: @mutable [u8]) -> u64
    requires output.length > 0
    reaches none;

data Reader<'a, some S> {
    state: @'a mutable S;
    read: ReadInto<S>;
}

machine read_one(reader: @mutable Reader<some S>, output: @mutable [u8]) -> u64
requires output.length > 0
{
    (reader.read)(reader.state, output)
}

let mutable readers: [Reader; 2] = [
    Reader { state: @mutable constant, read: read_constant },
    Reader { state: @mutable toggle, read: read_toggle },
];
```

Each entry must pair a state with a machine for that same `S`. See
[some packages](../spec/language/some_packages.md).

## Narrowing a trait

A transparent refinement tightens an existing trait's contract without creating
a new trait to implement:

```omega
public trait LocalLogger<T> = Logger<T> {
    machine * reaches none suspends false blocks false;
}
```

Any `Logger<L>` implementation whose contract fits `LocalLogger<L>` is accepted
directly.

## Synthesized core traits

Request field-by-field equality on a record or payload-bearing sum with an
empty implementation of Core's `Equatable`:

```omega
data Point { x: i32; y: i32; }
StructuralEquality satisfies Equatable<Point> { }
```

Scalars and payload-free sums have `==` built in; records and payload sums opt
in explicitly.

## Where next

[Chapter 15](chapter_15_modules_imports_visibility.md) covers modules and
visibility. Complete rules live in
[conformances](../spec/language/conformances.md) and
[machine values](../spec/language/machine_values.md).
