# Data, literals, and lexical framing

`data` declares either a record or a sum. A record has only fields; a sum has
only cases, with one active case and its payload. Machines operate on values
through explicit parameters. Runtime callable fields store explicit machine
values without attaching machine declarations or an implicit receiver to data.
See [machine values](machine_values.md) and
[some data binders](some_packages.md).

`data Name<Parameters> = TypeExpression;` instead declares a
[transparent type alias](generics.md#transparent-type-aliases), adding no
fields, cases, nominal carrier, or storage wrapper.

## Records, sums and nested declarations

The compiler rejects any data body that mixes fields and cases. Combine common
fields with alternatives by storing a sum in a record field:

```omega
data Command {
    command_id: u64;
    operation: Operation;

    data Operation {
        case GetUser(user_id: u64);
        case CountUsers;
    }
}

machine targets_one_user(operation: @Command::Operation) -> bool8 { ... }

let command: Command = Command {
    command_id: 17,
    operation: Command::Operation::GetUser { user_id: 42 },
};
```

Here `command.operation` is an ordinary field and `Command::Operation` is an ordinary
sum: code constructs, moves, borrows, returns, stores, and passes it as a
generic argument like any other type.

**Nested declarations.** A record or sum body may declare nested `data` types
after its fields or cases, to any depth. Nesting introduces a scoped name and
nothing else—no field, case, constructor argument, positional pattern slot, or
cleanup action. The nested name is visible throughout the enclosing declaration
(including earlier lines) and outside as `Owner::Name`. It has its own default
domain (including any `requires` and `access` policy), neither owes nor
satisfies its owner's invariants,
captures no value of its owner, and can be held by any type that can name it.
Declare shared types at module scope and hold them in fields the same way.

**A field declared with its type.** Writing `name: data Type { ... };` in a
field or case payload is shorthand for the member `name: Type` paired with the
nested declaration `data Type { ... }` inside the enclosing data declaration:

```omega
data Command {
    command_id: u64;

    operation: data Operation {
        case GetUser(user_id: u64);
        case CountUsers;
    };
}
```

A type declared inside a case payload still lives under the enclosing data type,
as in `Source::Node`—a case is not a scope. The inline form takes no generic
parameters of its own, so declare parameterized nested types separately and
apply them at the field. Declare each name once and refer to it by name in later
members.

**Names.** Nested data shares its owner's single member namespace with cases and
attached domains; collisions reject. A nested
[alias](generics.md#transparent-type-aliases) such as
`data Header = SharedHeader;` is transparent under the owner's name.

**Visibility.** Nested data inherits its owner's visibility recursively, just as
[fields and cases do](modules.md#visibility), and takes no `public` keyword of
its own. Referencing a separately declared type in a field does not alter that
type's visibility. Domain-owned access restrictions govern operations on values
without hiding the type's name.

**Generic context.** A nested declaration may reference its owner's ordinary
static parameters, which become part of its identity under the rule for
[nested machines](generics.md#applications-and-specialization):

```omega
data Envelope<Item> {
    body: data Body {
        case Value(value: Item);
        case Empty;
    };
}

let body: Envelope<u32>::Body = Envelope::<u32>::Body::Value { value: 7 };
```

`Envelope<u32>::Body` and `Envelope<bool8>::Body` are distinct types even if the
body never mentions `Item`, and constructing one needs no `Envelope` value. Type
identity never dictates representation; see
[schema and layout](reflection.md#schema-and-layout). An owner's
[`some` binder](some_packages.md#declaration-and-construction) is a per-value
witness rather than a type parameter, so it is not inherited; pass it explicitly
to a parameter declared on the nested type:

```omega
data Packet<'lease, some Inner> {
    payload: Payload<Inner>;

    data Payload<Target> {
        value: @'lease Target;
    }
}
```

The nested type is `Packet<'lease>::Payload<Target>`. Pass runtime-value indices
explicitly as well.

A sum held in a field has the same layout freedoms and rules as any other field;
nesting adds no packing restriction or size guarantee. A
[layout plan](../layouts/plans.md#home-layout-realization) must preserve
ordinary references, reads, writes, loans, and representation commitments; a
reference to the field points to its
[original storage](../terminal-psi/structural_access.md#referent-identity), and
the compiler never selects optional packing that would break a valid use.
Nesting and holding by value add no extra schema member, number, or
discriminator beyond the field itself.

## Construction and case identity

Numbered members put their schema number before the declaration keyword:

```omega
data Reading {
    #1 sensor_id: u32;
    #2 recorded_at_ms: u64;
    #3 sequence: u32;
    #4 state: State;

    data State {
        #1 case WarmingUp;
        #2 case Sample(#1 temperature_celcius: i32);
        #3 case Fault(#1 code: u32);
    }
}
```

Write `#ID case Name`, not `case #ID Name`. Unnumbered cases use `case Name`, and
there is no shared `case { ... }` block. Cases are mutually exclusive schema
members, not simultaneously present fields. Each declaration and each case
payload has its own numbering scope, so a payload's `#1` neither names a case
nor collides with a field of the holding record. Ordinary schema numbering,
number retirement, declaration-order, and stable-identity rules apply, with no
extra case-group field, number, or discriminator.

### Explicit field omission

A record or case literal without `..` must name every runtime field. A trailing
standalone `..` explicitly requests zero values for omitted runtime fields. Zero
storage never supplies authority, borrowed references, callables, or proof
witnesses.

When a literal is immediately consumed as an established value—in an immutable
`let` binding, call argument, return value, or nested sub-literal—every omitted
field and the complete aggregate must satisfy their default-domain,
qualification, establishment, and custody rules immediately.

When initializing a `mutable` local or writing a mutable place, `..`
zero-initializes every omitted field that has a zero representation—opening an
ordinary [invariant window](dependent_values.md#invariant-windows) if zero
violates a field or aggregate `requires` predicate—and leaves omitted fields
without a zero value (borrowed references, callables, authorities) as
uninitialized ownership holes. Later writes must close every open window and
hole before the place is observed, borrowed, returned, or disposed as an
established value; if initial establishment fails, cleanup runs only on fields
already established.

```omega
data Options {
    timeout_ms: u32;
    retries: u32;
}

let exact: Options = Options { timeout_ms: 1000, retries: 0 };
let defaults: Options = Options { timeout_ms: 1000, .. };
let missing: Options = Options { timeout_ms: 1000 }; // Rejected: retries missing.
```

Adding a runtime field forces exhaustive literals to update. An immediately
consumed or immutable literal using `..` accepts the new zero field only if the
whole value remains valid; a `mutable` local using `..` opens an invariant
window or initialization hole until later writes establish it. Required nonzero
or computed values must still be written before observation.

A literal may contain at most one `..`, placed after all field initializers,
with no operand and no evaluation. `Type { .. }` requests zero for every runtime
field; `Type { }` is exhaustive only when the type has no runtime fields. `..`
is neither record-update/spread syntax nor a pattern rest binding, and it
changes no array length, range endpoint, or positional-call rule.

In a case literal, `..` covers omitted fields of the chosen active payload only;
it never selects a case, initializes inactive payloads, or bypasses case
constraints. Nested literals govern their own omissions—an outer `..` never
authorizes omissions inside an inner literal.

Fields have no declaration-site default initializers; write ordinary constructor
machines for nonzero or computed defaults. See
[establishment](dependent_values.md#default-domains-and-zero-initialization).
Erased fields follow
[erased construction](../proofs/contracts.md#explicit-erased-bindings): an
accessible nullary constructor may fill an omitted term without needing runtime
layout or a zero value, independently of `..`.

Field and case-payload relationships belong in the data declaration's `requires`
clauses; reading payload fields requires knowing the active case. Field and
payload types never take bracketed scalar range suffixes. Construction and every
restoring write must prove the default-domain clauses.

Write a sum value as a case literal, and pass it as an ordinary field
initializer in an enclosing record. Initializers evaluate once each in written
order. A record's own fields stay accessible regardless of any nested sum's
active case, whereas payload fields need active-case knowledge. Partial
construction and disposal follow
[ownership order](ownership.md#construction-and-disposal-order).

Every case implicitly declares a same-named domain: `Type::Case` names case
membership in domain position. A payload-free case also serves as a value;
payload-bearing cases require a case literal (with `..` if omitting runtime
fields). Cases, nested data, and attached domains share their owner's member
namespace, and data never owns machine declarations; collisions reject instead
of ranking by priority. See [dispatch](patterns.md) for pattern rules.

Case values always require their carrier-qualified path. Expected types,
imports, and local context never infer a case owner for a bare name: write
`Light::On`, never `On`. Payload-bearing values require a qualified literal like
`Command::Move { delta_x: 1, .. }` when omitted fields are zero-valid; bare
`Command::Move` names the case domain, not a partially constructed value. This
rule applies everywhere: locals, arguments, returns, comparisons, and nested
expressions.

Cases are nominal, not foreign integers, and `#ID` is schema identity rather than
a runtime tag value. Foreign codes cross in their integer carrier and convert
through checked mapping machines with an explicit unknown-code case; no raw
integer silently builds a sum value.

A sum's zero representation selects the first declared case with a recursively
zeroed payload. That value is usable only once the active case's default-domain
obligations hold; inactive payloads need no establishment. Zero implies neither
semantic emptiness nor authority, and the first case need not be payload-free.
[Home-layout realization](../layouts/plans.md#home-layout-realization) may fold
case identity into payload representation and omit a separate tag when doing so
preserves all language semantics, including zero's meaning, mutation,
observation, and custody; a repairable payload predicate alone does not prove
its excluded bit patterns stay unused throughout those operations. External
binary placement uses [layout policies](../layouts/plans.md), not inferred
native offsets.

Value equality and domain membership are distinct. Executable structural
equality compares a record's fields, or a sum's active case and active payload,
never inactive storage or padding. Primitives and payload-free sums have
intrinsic equality; records and payload-bearing sums require a declared
conformance or synthesis under
[Equatable](conformances.md#core-equality-acquisition). Adding a payload case
requires that declaration rather than quietly switching tag equality to field
equality. Value `==` keeps the chosen comparison in facts. Explicit
`|proof|::Identity::<Value>(left, right)` states
[proof-relevant identity](../proofs/contracts.md#data-identity-in-facts) without
needing an executable equality machine. Structural equality exposes checked
component comparisons; deriving identity needs the appropriate bridge law and
never silently reinterprets float fields.

## Case constraints

Individual cases have no `requires` clause. Express case-dependent validity as
ordinary whole-value predicates in the data declaration's default-domain
`requires`, using `self` under
[predicate subjects](domains.md#declaration-and-membership):

```omega
data Value<Stored>
    requires ((self in Value::Integer) && Stored == i32)
       || ((self in Value::Boolean) && Stored == bool8)
{
    case Integer(value: i32);
    case Boolean(value: bool8);
}

data Interval
    requires (self in Interval::Empty)
       || ((self in Interval::Range) && self.low <= self.high)
{
    case Empty;
    case Range(low: u64, high: u64);
}
```

Data `requires` clauses accept ordinary well-formed contract propositions:
Boolean combinations, exact type equations, and value couplings referencing
enclosing generic parameters, fields, `self`, and other in-scope contract names.
Above, `self.low` and `self.high` are legal because the preceding conjunct
establishes the Range case. Inactive payloads cannot be projected, and a
predicate cannot assume the default domain it is proving to justify its own
terms. A field's qualification constrains that field, not the enclosing sum's
case. A `data requires` clause cannot write a scalar predicate directly against
an atomic cell field (such as `value <= 100` for `value: AtomicU32`), because an
atomic cell is a concurrently mutable storage cell rather than a scalar; put
standing bounds on the atomic's domain-qualified value type (`Atomic<u32 in Domain>`)
instead ([atomic operations](concurrency.md#atomic-operations)).

This adds no case-local generics or hidden existential binders. A conformance
obligation never selects an implementation or creates evidence; ordinary
[explicit selection](conformances.md) and
[proof-term rules](../proofs/contracts.md) still apply.

With Fields for record field validity, Payload(case_index) for case `case_index`'s payload
validity, and Predicate(self) for all data-level `requires` clauses, the full
default-domain condition is:

```text
record:  Fields AND Predicate(self)
sum:     Predicate(self) AND
             OR over cases case_index (active_case == case_index AND Payload(case_index))
```

A record holding a sum links the sum's case to its own fields and parameters by
testing the field place:

```omega
data Command<Response>
    requires ((self.operation in Operation::GetUser) && Response == User)
       || ((self.operation in Operation::CountUsers) && Response == u64)
{
    command_id: u64;
    operation: Operation;
}
```

A case predicate applies to any place and establishes a fact about that exact
place. Matching `command.operation` on an established `Command<Response>` combines the matched
case with `Command`'s predicates, giving the `GetUser` arm `Response == User`. Put
constraints about the sum alone on the sum, and constraints tying it to holder
fields on the holder.

Omitting a data `requires` clause contributes true without waiving payload
validity. Inactive payloads have no establishment or ownership obligation, and
cannot satisfy a conjunct requiring their case. Named generic domains can state
the same predicate; data `requires` enforces it on every established value of
the carrier.

Construction proves the full default domain before yielding an established
value. Matching combines that domain with the selected case under
[arm-local fact rules](patterns.md): in Value<Stored>, matching Integer proves
Stored == i32, and in Interval, matching Range proves self.low <= self.high. A type
equation reveals an equality; it never reassigns a generic parameter,
reinterprets bytes, or runs a runtime type test. Constructing `Integer` as
`Value<bool8>` rejects, and matching that combination yields a contradiction
rather than a conversion.

Value couplings follow the same
[establishment and mutation rules](dependent_values.md) as type-wide invariants.
Changing a case or its payload invalidates dependent place facts, while
snapshots keep their own subjects; the active value's full conditions must hold
again before observation. Zero storage and generic bodies follow the
[default-domain gate](dependent_values.md#default-domains-and-zero-initialization).
This gives constrained-case GADT behavior using ordinary domains—without
case-level `requires`, wrappers, new data kinds, implicit boxing, runtime type
tests, general existential packaging, or extra layout optimizations.

Mathematical interpretation uses the
[native inductive profile](../proofs/inductive_profile.md), and supports
recursive types as well. An equality-payload encoding may handle some cases
without justifying arbitrary indexed recursion. Checked encodings preserve case
conditions and induction/computation rules without picking physical layout or
merging nominal identities.

## The uninhabited type `Never`

Core defines one ordinary uninhabited data type:

```omega
public data Never requires false { }
```

Because its default-domain predicate is `false`, no value of `Never` can ever be
established. Construction, zero storage, `..` omission, reflected construction,
representation recasts, and foreign boundaries all owe that predicate and cannot
prove it. The compiler treats `Never` by its semantics, not by name: the rules
below apply to any type proved uninhabited via its default or named domains.
Proof is automatic for `Never` itself and for any record—or sum whose every case
has—a `Never` field; other uninhabited types need explicit evidence, and failing
to prove a type inhabited does not prove it empty.

**Results.** A machine returning `-> Never` cannot return normally; see
[published no-return](state_contracts.md#published-no-return). An expression
whose declared type is proved uninhabited fits wherever any type is expected: no
value is produced or converted because normal completion never happens. An
impossible postcondition rules out normal continuation without changing the
expression's declared type: `let count: u32 = stop()` succeeds for a
`-> u32 ensures false` callee because the types match, whereas
`let flag: bool8 = stop()` rejects.

**Coverage.** A case whose payload is proved uninhabited needs no arm under
[coverage](patterns.md#coverage-and-domain-tests):

```omega
data Outcome<Value, Error> {
    case Ok(value: Value);
    case Failure(error: Error);
}

machine take_value(outcome: Outcome<u32, Never>) -> u32 {
    transition outcome {
        Outcome::Ok { value } -> value,
    }
}
```

A body generic over `Error` must still handle `Failure` unless its own contract proves
`Error` uninhabited; a caller instantiating `Error` with `Never` does not exempt the
generic body.

## Lexical profile

Source files are valid UTF-8 with ASCII syntax. Identifiers match
`[A-Za-z_][A-Za-z0-9_]*` and compare by exact bytes. No identifier is reserved
for builtin types; [builtin type names](modules.md#builtin-type-names) defines
which declarations may share a builtin type's name. Syntactic whitespace is
strictly space, tab, carriage return, and line feed. Punctuation, operators,
keywords, and numbers use ASCII; non-ASCII bytes appear only inside comments and
literal bodies. Other Unicode whitespace rejects, and host Unicode tables,
normalization, or confusable-name heuristics never affect tokenization.

`some` introduces a per-value type binder in data parameter lists; it is neither
a visibility modifier nor an alternate syntax for ordinary type arguments.

Unicode identifiers and raw-payload literals are excluded from this lexical
profile.

## Integer radix spellings

Integer literals support decimal, hexadecimal `0x`, binary `0b`, and octal `0o`
bases, digit underscores, and explicit carrier suffixes:

```omega
let mask: u16 = 0xFFFFu16;
let byte_divisor: u32 = 0x1_0000u32;
```

Base and underscores affect spelling only, never numeric value or overflow
policy. Above, `byte_divisor` is `65536`, not the maximum `u16`. Carrier limits
live in [core integer/float APIs](numeric_values.md#core-integer-and-float-apis);
hex literals require no limit lookup. Use clear radix spellings or named
constants for bit layouts and masks rather than opaque decimal numbers.
Quoted-byte `\xNN` escapes below are separate literal syntax.

Concrete integer suffixes accept any positive decimal width from
[width-indexed integers](numeric_values.md#width-indexed-integers), such as
`17u13` or `41u257`; the short carrier name is identical to the indexed type.
Symbolic widths use an expected indexed type or an explicit exact conversion.
Bare `i` and `u` suffixes stay unbounded computational carriers.

## Quoted bytes

A quoted literal produces raw bytes with shared byte-view type `@[u8]` and no
encoding domain. Its runtime view points to immutable image storage rather than
an invocation-local owner, so it is valid for any lifetime while that image
stays live—a machine can return it at a
[caller-chosen result lifetime](lifetimes.md#caller-chosen-result-lifetimes).
UTF-8 source framing neither turns the literal into text nor normalizes or
transcodes its bytes: `"A"` contains the byte `0x41` and `"a"` contains `0x61`,
so they differ. A library may define case-insensitive comparison on an explicit
[byte domain](domains.md#byte-containers-and-encoding-domains); domain
qualification never alters the underlying bytes.

The lexer copies literal-body bytes directly except for these escapes:

| Escape | Byte |
| --- | --- |
| `\n` | `0x0A` |
| `\r` | `0x0D` |
| `\t` | `0x09` |
| `\0` | `0x00` |
| `\\` | `0x5C` |
| `\"` | `0x22` |
| `\xNN` | The byte specified by two hexadecimal digits. |

Codepoint escapes and raw newlines inside quotes reject, keeping literal values
independent of checkout line endings. Encoders and normalizers are ordinary
library machines, and embedding external files requires admitted build inputs.
Explicit qualification proves the chosen encoding's predicates rather than
relying on compiler-guessed text semantics.

In an exact-width owned fixed-array constant or evaluator result, a quoted
literal copies its bytes straight into the array. Lengths must match exactly—no
truncation, padding, or hidden live-length field. Temporary evaluator views
cannot escape; only an owned value snapshot crosses the result boundary.
Constant interning is an unobservable optimization, not storage identity. See
[constants](constants.md) and [semantic evaluation](evaluation.md).

## Qualified array elements

In a fixed-array type, a domain written on the element type qualifies each
element: `[u8 in Domain; 4]` holds four elements of type `u8 in Domain`, and indexing it
yields `u8 in Domain`. In `[u8; 4] in Domain`, the domain qualifies the whole array, while
each element has type `u8`. In both forms, the domain must admit the carrier it
qualifies. Computing the array's extent keeps the qualification on the same
carrier.
