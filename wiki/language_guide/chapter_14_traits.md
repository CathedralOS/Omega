# Chapter 14: Traits and runtime machine values

A trait declares named machine requirements (and optionally fields and
constraints). An implementation is a named record that supplies them.

## A trait and an implementation

```omega
public data Card { power: u32; cost: u32; }

public trait Ranked<Element> {
    machine before(item: @Element, other: @Element) -> bool8;
}

public PowerOrder satisfies Ranked<Card> {
    machine before(card: @Card, other: @Card) -> bool8 { card.power < other.power }
}

CostOrder satisfies Ranked<Card> {
    machine before(card: @Card, other: @Card) -> bool8 { card.cost < other.cost }
}
```

Each implementation has its own name, and the target type is an ordinary trait
parameter—there is no `impl Trait for Type` and no `Self`. Related types are
just extra trait parameters, such as `trait WireEncodable<Value, Message>`.

## Using an implementation

```omega
machine comes_first<Element, const Order: Ranked<Element>>(left: @Element, right: @Element) -> bool8 {
    Order::before(left, right)
}

let by_power: bool8 = comes_first::<Card, PowerOrder>(@left, @right);
let by_cost: bool8 = comes_first::<Card, CostOrder>(@left, @right);
```

The caller names the implementation explicitly, and each call compiles to a
direct call.

## Defaults and supertraits

A trait machine with a body is a default; implementations may omit it. A trait
can require another trait with `: Other<Target>` (or `requires Other<Target>;`):

```omega
trait Resettable<Target> {
    machine set(counter: @mutable Target, value: i32);
    machine reset(counter: @mutable Target) { Resettable::set(counter, 0); }
}

trait ManagedCounter<Target>: Resettable<Target> {
    machine increment(counter: @mutable Target);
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

trait Codec<Value> {
    machine encode(value: @Value, output: @mutable [u8]) -> u64 reaches none;
    machine decode(input: @[u8], output: @mutable Value) -> bool8 reaches none;
}

WireCodec satisfies Codec<PlayerMessage> {
    Codec::encode = |encoder_library|::encode;
    Codec::decode = |decoder_library|::decode;
}
```

Stable `#<id>` field and case tags identify members across versions, while the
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
trait Ordered<Element> {
    machine < before(left: Element, right: Element) -> bool8;
}

Ascending satisfies Ordered<Card> {
    machine before(left: Card, right: Card) -> bool8 { left.power < right.power }
}

machine choose<Element, const Order: Ordered<Element>>(left: Element, right: Element) -> bool8 {
    left < right
}
```

Outside generic code, bind an operator with a free or module-qualified machine
(never a data type, because data is not a code namespace):

```omega
machine < card_less_by_power(left: Card, right: Card) -> bool8 {
    PowerOrder::before(@left, @right)
}
```

## Binding a machine to a requirement

When a generic asks for a single trait requirement, matching the signature is
not enough—the machine must be explicitly bound with `satisfies`:

```omega
trait Tidy<Target> { machine clear(item: @mutable Target); }
machine tidy<Target, const Action: Tidy<Target>::clear>(item: @mutable Target) { Action(item); }

machine zero(item: @mutable u32) { item = 0; }                       // unbound
machine wipe(item: @mutable u32) satisfies Tidy<u32>::clear { ... }  // bound at declaration
const zero_tidy = (zero satisfies Tidy<u32>::clear);                 // bound by expression

tidy::<u32, wipe>(@mutable counter);       // accepted
tidy::<u32, zero_tidy>(@mutable counter);  // accepted
tidy::<u32, zero>(@mutable counter);       // Rejected: zero is not bound.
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
machine save_static<Value, const Format: Codec<Value>>(value: @Value, output: @mutable [u8]) -> u64 {
    Format::encode(value, output)      // direct call
}

machine save_dynamic<Value>(format: @Codec<Value>, value: @Value, output: @mutable [u8]) -> u64 {
    (format.encode)(value, output)     // indirect call through record
}
```

A non-boundary trait requirement that omits `reaches` defers to the chosen
implementation and works only statically. See
[open callable contracts](../spec/language/effects.md#open-callable-contracts)
and [Chapter 19](chapter_19_capabilities_effects_boundaries.md).

### Different state types in one container

A `some State` parameter lets each element pair its own state type with a matching
machine, replacing trait objects and closures:

```omega
data ReadInto<State> = machine(state: @mutable State, output: @mutable [u8]) -> u64
    requires output.length > 0
    reaches none;

data Reader<'state, some State> {
    state: @'state mutable State;
    read: ReadInto<State>;
}

machine read_one(reader: @mutable Reader<some State>, output: @mutable [u8]) -> u64
requires output.length > 0
{
    (reader.read)(reader.state, output)
}

mutable readers: [Reader; 2] = [
    Reader { state: @mutable constant, read: read_constant },
    Reader { state: @mutable toggle, read: read_toggle },
];
```

Each entry must pair a state with a machine for that same `State`. See
[some packages](../spec/language/some_packages.md).

## Narrowing a trait

A transparent refinement tightens an existing trait's contract without creating
a new trait to implement:

```omega
public trait LocalLogger<Target> = Logger<Target> {
    machine * reaches none suspends false blocks false;
}
```

Any `Logger<Target>` implementation whose contract fits `LocalLogger<Target>` is accepted
directly.

## Synthesized core traits

Request field-by-field equality on a record or payload-bearing sum with an
empty implementation of Core's `Equatable`:

```omega
data Point { x_coordinate: i32; y_coordinate: i32; }
StructuralEquality satisfies Equatable<Point> { }
```

Scalars and payload-free sums have `==` built in; records and payload sums opt
in explicitly.

## Where next

[Chapter 15](chapter_15_modules_imports_visibility.md) covers modules and
visibility. Complete rules live in
[conformances](../spec/language/conformances.md) and
[machine values](../spec/language/machine_values.md).
