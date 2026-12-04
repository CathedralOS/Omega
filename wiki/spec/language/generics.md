# Generic declarations and static machine parameters

Data declarations may also take [`some` binders](some_packages.md), whose
witness is chosen per value and omitted from the external type application. A
`some` binder is not a machine generic binder and does not replace `machine F`.

Generic declarations bind types, values, machines, or explicit conformance
evidence. Value binders distinguish runtime-capable `Count: u32` from static
`const Count: u32`. The compiler checks generic bodies against their declared
requirements; concrete selections never silently strengthen a generic API.
Runtime indices obey [dependent-value rules](dependent_values.md), not
const-generic substitution. Lifetime binders follow [lifetimes](lifetimes.md).

Requirement syntax follows
[unified requirement clauses](state_contracts.md#requirement-clauses); it
neither merges static admission with runtime entry obligations nor flattens
nested callable contracts.

A static callable parameter uses `const Step: StepType` for a structural
contract named by a [callable alias](machine_values.md#named-structural-callable-types),
or `const Step: Trait::requirement` for a nominal contract under
[typed static parameters](#typed-static-parameters). The type must be an
originating contract, never guessed from a call's shape or current consumers. A
wrapper's `const Step: machine` parameter may instead get its exact type by
[inference](#inferred-callable-parameter-types). Missing or conflicting
contracts reject, and neither form infers whole-trait conformance evidence.

## Integer carrier constraints

The [integer carrier families](numeric_values.md#integer-carrier-families) are
constrained via ordinary `requires` clauses on type parameters. A checked
classification fact unlocks the operations of that carrier; open families check
symbolically under their shared contracts rather than enumerating widths or
selecting implementations implicitly. Width parameters of `i<N>` and `u<N>` are
positive proof-static `u64` values using normal static substitution, canonical
identity, and proved index compatibility.

In a carrier-generic domain, a requirement proving integer-family eligibility
of its type parameter is a generic admission obligation checked before the
subject predicate under that carrier's operations. Failure rejects the domain
application instead of forming an empty domain on an invalid carrier; an
admitted carrier with an unsatisfiable value predicate still yields an ordinary
empty domain.

Checking recognizes the type-classification proposition itself—not the query's
spelling or first-clause position. Carrier eligibility depends solely on
generic arguments and must hold independently of the value predicate, which
cannot justify its own formation. Repeated requirements conjoin in scope.
Classifying a carrier grants no value qualification, access route, atomic
realization, or foreign calling convention.

## Generic machine requirements

Named decision: `generic-requirement-evidence-binders`, settled 2026-11-03.

Machine requirements accept every generic binder kind an ordinary machine
accepts, including named implementation parameters such as
`const Order: Ordering<T>`. This covers ordinary traits, boundary traits, and
static callable requirements; declaring a requirement never drops a binder kind
its checked implementation can use.

```omega
boundary trait Sorting {
    machine sort<T, const Order: Ordering<T>>(
        items: @mutable [T]
    )
        reaches none;
}
```

Here `Ordering<T>` is an ordinary trait, and the caller passes the exact
ordering implementation at each static application just as for any generic
machine. The selected body declares matching ordered binders, kinds, and
requirements and satisfies the full contract for every admitted application.
Binder names may differ, but identities and substitutions must match. Hardcoding
a concrete implementation inside the body cannot satisfy a requirement
quantified over `Order`.

For a boundary requirement, Build selects the realizing implementation for each
target; it never chooses or fills `Order`, enumerates generic arguments, or
strengthens caller requirements. Specialization preserves the caller's exact
static selections, while runtime-capable value binders keep ordinary
value-argument semantics. Executable applications follow ordinary demand and
realization rather than a runtime generic engine, with neither a generic
foreign ABI nor implicit native adapters.

Static generic eligibility never confers unrestricted runtime polymorphism.
[Machine values](machine_values.md) need closed callable signatures, so bind
type, machine, and evidence arguments before constructing one. Explicit finite
value families keep their declared tuple contracts under
[callable dispatch](../terminal-psi/dynamic_dispatch.md#finite-generic-method-families).

[Some data binders](some_packages.md) choose a type per packaged value rather
than per external type application. A generic helper may construct a package
from its concrete argument, and the package's uniform borrowed representation
needs no global roster of helper instantiations or hidden types.

## Applications and specialization

An `asm machine` uses the same binders and machine-satisfaction rules, with no
asm-specific generic or iterator system. Every specialization must justify its
instruction widths, layouts, copy rights, and target obligations; selecting an
assembly callback implies no textual expansion, unrolling, or inlining. See
[generic assembly](assembly.md#generics-slices-and-tracked-storage).

Nested machines may reference enclosing static generic selections (types,
static values, machine selections, and conformance evidence) by exact
declaration identity. Elaboration preserves that context in the nested
machine's application identity so flattening never binds by spelling or merges
distinct outer applications. This is not a runtime closure: pass runtime-value
generic subjects explicitly when a nested machine needs them, and enclosing
lifetime binders constrain explicit references without supplying an activation
or borrowed storage. See [nested machines](machines.md#nested-machines-and-identity).

Type arguments use angle brackets. `const N: u64` binds a static value usable
in layouts, ranges, and contracts; `N: u64` binds a value that may be static or
supplied at runtime. Every application checks the full argument tuple—including
kinds, ranges, and constraints of unused parameters—and rejects conflicting,
excess, or incomplete selections.

Ordinary type/result inference may recover omitted arguments from runtime
arguments, expected destinations, and selected static-machine contracts when
one exact application is determined. Inference never waives a binder's declared
carrier or obligations, and named constants and forwarded binders must match
that carrier before canonical identity erases source names. Authored local
annotations remain independent store obligations, while inferred call results
use the selected application's substituted result. See
[Inferring operand types from a generic result](#inferring-operand-types-from-a-generic-result).

## Transparent type aliases

Named decision: `transparent-generic-type-aliases`, settled 2026-10-27.

A `data` declaration written with `=` and a type expression is a transparent
alias, not a new nominal type:

```omega
public data CLayout<T> = LayoutStorage<T, CAbiPolicy<T>>;
data ByteBuffer<const Capacity: u64> = Buffer<u8, Capacity>;
data SmallBytes = ByteBuffer<64>;
```

Aliases partially apply an existing constructor—fixing, forwarding, reordering,
or computing arguments while exposing the remaining parameters. Their binders
use the same type, lifetime, value, static-machine, and named-implementation
kinds and contracts as other generics. A callable alias takes any parameters
its signature needs from an enclosing declaration explicitly, while invocation
binders belonging to the callable stay inside its signature.

`Buffer` and `CAbiPolicy` above are ordinary declarations with no alias-specific
compiler magic. General aliases are distinct from the domain-conjunction
aliases in [domains](domains.md#aliases-and-identity).

Expansion substitutes exact declaration identities, checks every underlying
argument and obligation, and runs before canonical type identity and matching.
An alias and its full expansion are the same type—same representation, ABI,
multiplicity, cleanup, qualifications, access, and lifetimes. An alias may
assert its target's multiplicity under normal property rules; a carry list is
invalid on both alias and target. There is no wrapper field, constructor,
conversion, nominal case owner, or new ownership identity; data construction,
case qualification, and matching name the underlying carrier. An alias cannot
weaken requirements, hide an incompatible representation, or turn a conversion
into type equality. For nominal distinction, declare an ordinary `data` type
with a body.

Closed alias arguments may run admitted compile-time code: computed const
values keep their declared carrier and canonical value, and selected machines
or implementations keep their code/evidence identity. Runtime-capable indices
keep exact runtime subjects and never silently become compile-time constants.
Alias expansion grants no host access or exemption from
[evaluation admission](evaluation.md).

Alias expansion must be acyclic, including indirect and growing generic cycles;
normalization reports the cycle instead of looping. Name resolution,
visibility, public-signature exposure, and retained private implementation
identities follow existing rules, and exporting an alias grants no right to
inspect or name private constituents. The compiler records enough provenance
for diagnostics, serialization, and replay without making the alias spelling a
semantic or ABI key. Aliases add neither higher-kinded parameters nor ambient
conformance search.

## Closed applications and canonical identity

Closed static values use
[canonical static identities](evaluation.md#canonical-static-identities), so
equivalent literals and named canonical values share one application identity.
Anonymous numeric expressions check under their expected carrier's
[exact rules](numeric_values.md), not decimal spelling. Target-semantic
observations may serve as arguments and carry their exact
[target dependencies](evaluation.md#target-dependent-applications).

Substitution follows declaration identity across bodies, contracts, field
types, and nested applications. Const values keep their declared width and
arithmetic policy. Static data applications keep their generic base and exact
argument tuple; substituted fields determine layout, never rendered names or
provenance encodings. Runtime indices keep the declaration identity plus exact
value-subject bindings and are never static specialization or cache keys.

Generic fields obey ordinary ownership, borrowing, and cleanup, including
active payloads' substituted linear obligations. Concrete runtime applications
need valid layout, whereas proof-only applications gain no runtime layout just
by being closed. [Binding properties](ownership.md#property-declarations)
constrain generic multiplicity independently of const range requirements.

Static dispatch and monomorphization are the baseline for static applications;
runtime-capable bodies may share code taking ordinary value arguments. Any code
sharing or specialization must preserve checked application identities,
contracts, ownership, and observable behavior.

## Value binders and const requirements

| Binder | Contract |
| --- | --- |
| `Count: u32` | Runtime-capable value index; a static argument is also permitted. |
| `const Count: u32` | Value must be statically known within the compiled specialization. |

`const` is a staging requirement, not an optimization hint. Omitting it still
allows specialization when a value is known; writing it lets the body rely on
static layout or static-only operations without a runtime fallback. It says
nothing about variable mutability and never lets a mutable variable's later
value act as an earlier type index.

The following illustrates a runtime-capable application and its checked bound
(not an already supported parser/compiler example):

```omega
machine prefix_count<Count: u32>(items: @[u8]) -> u32
requires
    embed(Count) <= embed(items.length)
{
    Count
}
```

Both `prefix_count::<16>(items)` and `prefix_count::<count>(items)` are valid
once the caller proves the requirement. The dynamic form may lower to one body
taking `Count` as an ordinary argument rather than compiling a machine per
input value. While this example could use an ordinary parameter, value-indexed
applications also link parameter/result types, domains, and stored objects
through one bound subject.

For example, this default-domain coupling ties a field to a possibly runtime
limit:

```omega
data Index<Limit: u32>
requires
    value < Limit
{
    value: u32;
}
```

Constructing an instance must prove the coupling; the declaration creates no
inhabitant when `Limit` is zero. The index stays proof-only when no operation
needs its runtime value.

Every body must have a valid realization for all admitted arguments. Using a
dynamic binder in a static-only position rejects unless an explicit checked
dispatch route or other supported realization supplies the static value. The
compiler never silently promotes a public binder to `const`, invents a fallback
body, or converts a runtime choice into an unrelated static type.

## Runtime index identity and storage

Type equations and domain matching follow the rules below; knowing a runtime
argument's type never makes its value static.

An application binds the argument's exact value at that program point under
normal evaluation and lifetime rules. Later reassignment to the source variable
never retags existing indexed values. Treating applications with different
runtime subjects as compatible requires a checked relation (such as equality
from a guard); matching variable names prove nothing. Mutation and dependent
loans follow normal invalidation and witness rules, and indexing a linear
resource never duplicates or erases custody.

When executable operations need an index, keep it as ordinary data, an
argument, or an existing descriptor field; erase proof-only uses where valid.
Value indexing creates no runtime proof object, JIT, hidden allocation, or
global type factory. An index escaping with a result stays tied to it via an
explicit parameter, result, or carried-data contract—with no invented
existential packaging syntax or dynamic ABI.

An extent index specifies logical shape, not backing storage. Inline fixed
arrays keep static extents like `[u8; Capacity]` under `const Capacity: u32`.
Runtime-capacity owners need explicit backing or allocation plus initialization,
size-arithmetic, lifetime, and failure contracts; fixed runtime capacity
implies neither growth nor automatic reallocation.

[Typed runs](../resources/typed_runs.md) own a runtime count of initialized
elements over supplied backing without creating a runtime-sized inline
`[T; N]`. Their custody and cell transformations supply the initialized-prefix
contract a library vector needs; a bare count or byte slice does not.

A range like `0..=65536` or a full `u32` carrier never instructs the compiler
to reserve its maximum on the stack. Fixed placement must fit the proved stack
plan; value binders grant no dynamic stack layout. Insufficient static
placement rejects, explicit runtime allocation handles its own failure, and the
compiler never silently boxes a value to make an application compile.

## Static type equality

`==` between type expressions states exact normalized type equality—not value
equality, assignability, matching layout, or conformance. Generic constraints
may combine type equations with Boolean connectives:

```omega
requires
    T == u16 || T == u32 || T == u64
```

Both operands must resolve in the type role; mixing a type and a value rejects
rather than turning a type into a runtime ID. Type equations also work as
static branch conditions: inside a branch where `T == u32` holds, operations
check `T` as `u32`, and after the branch only facts common to surviving
predecessors remain. Unspecialized bodies check every admitted alternative; one
caller never rescues an invalid generic body.

Outside such a branch, an operation on `T` is well-typed when every admitted
alternative supports it and its obligations hold for every alternative:
`requires T == u32 || T == u64` with `{ left + right }` checks addition as both
`u32` and `u64`. Checking the body once per listed alternative with `T` fixed
to each type suffices for a finite closed list; an open `T` has no such list
and relies only on its bounds.

A type equation in a contract guards subsequent conjuncts in the same
conjunction, just like a case test: in
`(T == u8 && result == 0u8) || (T == u16 && result == 0u16)`, conjuncts after
`T == u8` check left-to-right with `T` fixed to `u8`. When the equation is
false, that conjunction is false and later conjuncts do not evaluate, so
`min<u16>` simplifies to `result == 0u16`. Type parameters stay static even
with multiple alternatives, with no runtime type objects or RTTI.

A [case-dependent default domain](data_and_literals.md#case-constraints) may
tie case membership to type equations: construction proves the equation, and a
case match recovers it from the established predicates and selected case
(including when checking against an enclosing generic return type). Named
generic domains reason the same way. Generic parameters stay fixed; this adds
no constructor-local hidden types and changes no specialization or layout
rules.

Closed static type comparisons resolve at compile time. Types with runtime
indices keep their exact subject-equality obligations; static comparison never
turns an unknown runtime endpoint into a constant or generates a runtime type
test.

One normalizer owns source equality, generic matching, and canonical type
identity, tracking nominal owner, carrier, generic arguments, reference
access/lifetimes, and domain roles/provenance. Matching layout or bytes never
equates distinct nominal types. Transparent aliases expand first, while
independently named domains never merge just because their predicates appear to
have equal inhabitant sets. Type equality triggers no ambient conformance
search and never alters value `==`.

## Structural type equations and inference

A `requires` type equation relates declared binders, and structural matching
can infer omitted type or value arguments from known type structure:

```omega
domain<const Capacity: u64> u64::AtMost<Capacity>
    requires self <= Capacity;

data TinyBytes<Length, const Capacity: u64>
requires
    Length == u64::AtMost::<Capacity>
{
    storage: [u8; Capacity];
    length: Length;
}
```

`TinyBytes<u64::AtMost<256>>` binds `Capacity` to `256` without constructing a
dummy `Length` value. The array keeps a static extent and `length` stays an
ordinary runtime field, with normal initialization and invariant checks. A
general owning vector still needs its initialized-prefix and disposal protocol;
the equation does not supply those.

Every inferred parameter must have an explicit binder and declared kind.
Matching inspects exact constructors and parameter positions—domain
applications, fixed arrays, and declared generic applications—and repeated
occurrences must agree after normalization. Explicit arguments are fixed and
never overwritten by inference. Missing, cyclic, conflicting, or
underdetermined bindings reject and ask for an explicit argument; an occurs
check forbids self-referential definitions.

Bracketed scalar range shells are not type structure and cannot infer generic
arguments; use explicit binders/equations or a named indexed domain when its
nominal identity is part of the API. Bounds proved by `requires`, `ensures`, or
flow discharge obligations after selection and never pick specialization or
layout identity.

For ordinary data and machine applications, omitted arguments infer only when
structural equations plus argument/result inference determine one unique
substitution. Unanchored disjunctions never pick by declaration order, and all
occurrences must agree rather than just the first visited. Named conformances
keep their [explicit telescope rule](conformances.md#declaration-and-selection)
with no ambient search or omitted required arguments.

Inference selects arguments before checking compatibility. For example:

```omega
machine upper_bound<const N: u64>(value: u64::AtMost<N>) -> u64 {
    N
}
```

Passing a value declared `u64::AtMost<256>` without explicit `N` infers `256`
from its domain argument, not a tighter fact known about that value.
`AtMost<256>` and `AtMost<512>` stay distinct because predicate containment
grants no implicit variance; qualify a value for `AtMost<512>` explicitly after
proving its predicate, then call `upper_bound<512>`. The `TinyBytes` equation
requires exact qualified type equality.

Branch facts, literal values, and stronger private contracts never alter
declared type structure for inference—they prove obligations after selection.
If an actual lacks the needed domain-application structure, pass the argument
explicitly and prove the qualification rather than inventing a type from bounds.
Index expressions bind as a whole: matching `AtMost<N>` can bind `Limit + 1`,
but solving `N * 2 == 256` is not structural inference. A `const` index needs
static inputs; a runtime index binds only where the value binder and its
subject/lifetime rules allow dynamic values.

A zero-argument machine `upper_bound<const N: u64>() -> u64 { N }` simply
returns its bound `N`. `upper_bound::<N>()` needs no reflection, `upper_bound()`
cannot invent an unconstrained `N`, and no compiler primitive named
`upper_bound` is needed.

## Canonical domain-index matching

Closed domain arguments normalize under their declared carrier and selected
arithmetic using static identity rules, so `u64::AtMost<128 + 128>` and
`u64::AtMost<256>` name the same application. Formation and evaluation keep
their obligations—normalization never repairs an ill-formed expression. Bounds
from contracts are proof facts, never scalar type constructors or sources of
generic arguments.

Matching uses transparent alias expansion and canonical normalization, not
general predicate equivalence or heuristic theorem search. Symbolic indices
keep exact bindings and normalized expressions. Repeated inferred parameters
must agree consistently so stronger proof automation never alters inferred
constants, layouts, or public identity; separate proofs may establish
compatibility without renaming indices.

[Stable canonical index identity](../proofs/contracts.md#stable-canonical-index-identity)
uses constant evaluation, transparent aliases, and fixed core-operation
simplifications. User algebra laws and distributive expansion prove
[compatibility](../proofs/contracts.md#proved-index-compatibility) without
renaming indices, so a caller's proof budget never changes inferred arguments,
declaration matching, or specialization keys.

Open `Buffer<A * (B + C)>` and `Buffer<A * B + A * C>` can exchange values via
checked equality while keeping separate canonical keys; a conformance for one
does not automatically match the other. Use a shared canonical expression or
alias when declaration identity is required, or expose the relation via generic
index parameters and contracts. Separate symbolic keys may yield separate
specializations, while closed equal values share canonical value identity.

Root Build controls proof-discovery effort. An unresolved obligation may need a
higher search budget or an explicit theorem, but unequal keys never prove
mathematical inequality. Checked derivations carry through specialization and
published artifacts without re-searching under a consumer's smaller budget, and
normal formation, custody, and trust checks still apply.

Uninhabited domains are legal. Matching without a unique index rejects—emptiness
never picks an arbitrary capacity. Opaque domains and unbounded classifications
expose no implicit finite bound, predicates are never searched for a maximum,
and equal inhabitant sets never merge distinct domains. This is explicit
application matching, not a greatest-member operator or SAT solver; interval
reasoning may still prove obligations without affecting type identity or
inference.

## Explicitly derived bounded storage

Authors may deliberately use an explicit static domain argument as backing
capacity (as in `TinyBytes` above), which differs from implicitly reserving the
maximum of every runtime binder's range. Static capacities can also be computed
from explicit constants via admitted [semantic evaluation](evaluation.md);
matching an argument already in type structure needs neither computation nor
predicate reflection.

Capacity counts elements, not inhabitants—a length in `0..=256` needs up to 256
elements—and byte size also includes element size, alignment, and metadata.
Placement and total stack supply must fit independently before optimization.
Runtime live length never changes fixed backing extent; growth and spilling
need the container's explicit contract, and logical qualification grants
neither backing nor initialization authority.

## Finite specialization boundary

An explicit finite disjunction of equalities in a generic `requires` clause
defines a supported specialization family with no roster keyword or reflection
API. For example, a runtime-capable family with one shared result shape:

```omega
trait ByteScanner {
    machine scan<Width: u32>(bytes: @[u8]) -> u64
    requires
        Width == 16 || Width == 32 || Width == 64;
}
```

Each closed alternative binds the parameter to a constant of its exact carrier,
normalized into a deterministic duplicate-free set. With multiple parameters,
each alternative gives a complete correlated tuple rather than a silent
cross-product. Opaque predicates, inequality ranges, and carrier finiteness
never trigger enumeration. Proving membership is the caller's obligation;
invalid runtime inputs need explicit guards and outcomes.

A runtime-capable family may lower to generated dispatch over its closed bodies
when static-only operations require specialization, while static arguments pick
their body directly. `const` binders stay strict: runtime values enter
const-only kernels through a runtime-capable family or explicit branch, never
by silently relaxing `const`. Any general body outside the listed alternatives
must be authored under a contract admitting those inputs—the compiler invents
neither a fallback nor a failure outcome.

Every specialization must satisfy the public contract and be valid for the
target, independently checking SIMD availability, lane counts, immediates, and
mask conversions. Derived indices (like lanes from byte width and element size)
need arithmetic and divisibility proofs. Compile only demanded static
applications or the full family needed by dynamic dispatch; resource exhaustion
reports incomplete production rather than dropping cases, altering behavior, or
emitting unbounded JIT code.

Dispatch fixes one index across an operation, including calls into its
specialized loop—width selection need not repeat per SIMD instruction, and
per-region scan methods keep that boundary explicit. Repeated public calls may
still dispatch, unknown plugins stay dynamic, and a finite width set promises
no specific instruction or performance.

[Finite callable families](../terminal-psi/dynamic_dispatch.md#finite-generic-method-families)
keep canonical contract-and-tuple rows independently of target discovery, and
static conformances keep full requirement maps. Results may stay inside a
statically selected branch or share a representation; to return different
specialized results together, author an ordinary sum, a uniform borrowed
[some package](some_packages.md), or a specified owner/descriptor contract.
Index and result custody stay linked, with no implicit boxing, arbitrary
existential types, or unspecified variable-layout result ABI.

## Reflection boundary

Static type equality and structural binding need no runtime type objects.
[Semantic reflection](reflection.md) inspects an explicitly selected authorized
type and specializes typed member callbacks using the same family and
invocation-lifetime contracts. Its semantic schema is distinct from the
target-resolved [layout schema](../layouts/plans.md). Reflected identity uses
canonical type equality, not names or layouts; runtime metadata never becomes a
generic type argument, and dependent applications keep exact subject relations
instead of guessed static keys.

Per-member selection policies receive the actual qualified field type as a
static parameter and pick an operation or conformance through the
[scoped selection context](reflection.md#explicit-operation-selection)—never
ambient lookup or a field-declaration binder. Policies may combine generic type
rules with member-specific exceptions. Reflection never weakens types before
binding, turns `==` into assignability, or treats selection records as
conformance arguments. Compile-time code may separately compute and return an
[operation record](conformances.md#implementations-are-operation-records) under
ordinary reflection and access rules.

## Requirements and conformance evidence

Generic code proves declared preconditions and relies on declared guarantees.
Calls through a requirement follow its complete
[substitution contract](machines.md#substitution) (reach, suspension, blocking,
crashes, progress, and context-visible resources), and selected implementations
must refine it. Reach through a structural or nominal static callable or
conformance member uses the published
[reach dependency](effects.md#static-callback-reach-dependencies); suspension,
blocking, crashes, and termination use the remaining rows of
[static binder contract dependencies](effects.md#static-binder-contract-dependencies).
Generic bodies check against the abstract requirement envelope, while callers
substitute selected published contracts (never incidental stronger behavior). A
wrapper publishes a callback's result guarantee only via an authored
[result relation](effects.md#callback-result-relations).

Required member operations belong to named traits and arrive via explicit
implementation parameters like `const Order: Ranked<Element>`—a static parameter
of the trait's
[operation-record schema](conformances.md#implementations-are-operation-records).
Omega has no anonymous member requirement inferred or carried by `T::member(...)`;
use the structural callable form below for an independent callback.

[Named conformances](conformances.md#declaration-and-selection) governs
whole-map selection and explicit arguments to generic conformances: expected
shape validates a named map without discovering one or filling non-lifetime
arguments, and closed evidence binders forward their maps. Explicit trait type
parameters supply all needed data types—there is no implementing data subject,
`Self` binder, or associated type. Evidence parameters name implementations,
not data types.

Omitted reach on a bodyless non-boundary requirement defers to the selected
member's published row; an authored `reaches` clause bounds it (`reaches none`
requires empty reach). Omitted `crashes`, `suspends`, `blocks`, and
`terminates` take their uniform safe defaults (no crashes, no suspension, no
blocking, guaranteed termination). A public generic that may crash under those
requirements declares its crash ceiling like any other public machine.
Conformance evidence binders track separate dependencies per called member and
application—calling `Order::compare` never substitutes another row's reach.

<a id="static-machine-binder-categories"></a>
## Typed static parameters

Named decision: `typed-static-parameters`, settled 2026-11-10.
Generic parameter lists use one binder form, `name: Type`, optionally prefixed
with `const`. Machines, implementations, and machine descriptions are typed
values passed through that form rather than separate binder species:

| Role | Parameter | Permitted use |
| --- | --- | --- |
| Structural callable | `const F: Transform` | Static calls under the contract of the named callable alias. |
| Nominal callable | `const Handler: HookProcedure::call` | Static calls or contextual realization under that exact requirement. |
| Declaration identity | `const Requirement: \|reflect\|::CallableInfo` | Identity relationships only; no invocation. |
| Implementation | `const Order: Ranked<T>` | Calls to its exact selections, written `Order::member(...)`. |
| Inferred callable | `const F: machine` | As inferred under [inferred callable parameter types](#inferred-callable-parameter-types). |

```omega
data Transform = machine(value: u32) -> u32;

machine apply<const F: Transform>(x: u32) -> u32 {
    F(x)
}

machine sort<T, const Order: Ranked<T>>(items: @mutable [T]) { ... }

machine install<const Handler: HookProcedure::call>(slot: @mutable HookSlot) { ... }
```

`const` fixes when a value is known; it does not require the machine to run at
compile time, be effect-free, or inline, and selecting it performs no effects.
An optimizer's prediction of a runtime callable's target never satisfies
`const`. Value binders and runtime indices keep the rules of
[value binders](#value-binders-and-const-requirements): non-`const` indices
carry runtime subjects and never act as specialization keys. Generic and
ordinary parameter lists stay separate; this unifies only the generic list.

### Callable parameter types

A [transparent callable alias](machine_values.md#callable-types-and-construction)
names a structural signature and its [contract](effects.md#open-callable-contracts).
Every callable parameter needs a complete originating or inferred type—the
compiler never invents one from call sites, matching signatures, visible
conformances, or current consumers, even with a single whole-program
instantiation. Missing or ambiguous types reject; if only one implementation is
intended, call it directly instead of adding a generic parameter.

A requirement path in type position, `Trait<Arguments>::member`, types a
callable bound to that exact requirement, inheriting its shape, conditions,
operational ceilings, and boundary calling/entry plan without repeating the
signature. A machine with a matching signature is not automatically of that
type—only a selection
[bound to the requirement](conformances.md#binding-a-machine-to-a-requirement)
qualifies, and argument position never creates that binding. A signature-free
requirement path must identify one overload independently of its satisfiers. A
path in type position resolves by its left-hand name: a trait yields a
requirement type, while a data or scalar type yields a
[nested type](data_and_literals.md#records-sums-and-nested-declarations) or a
domain-qualified type.

Both nominal and structural calls contribute reach and crash dependencies under
their open or finite bounds, with no forwarding clause or extra row argument.
Generic bodies check suspension and blocking against the type's upper bound,
and applications substitute published
[operational dependencies](effects.md#static-callback-operational-dependencies)
for the caller's envelope. Declaration selection obeys normal visibility and
direct-dependency rules, including nested contracts.

Open callable contracts work anywhere a value is static (`const` parameters,
`const` locals, static record fields, compile-time results); runtime
materialization needs a closed contract with a finite envelope. Static
selection grants no purity, termination, or proof admissibility on its own.

A callable alias may describe a family whose signature binds its own static
parameters; such families work only statically, and each call passes explicit
arguments under [nested callable types](#nested-contracts-and-proof-families).

An executable static machine or conformance evidence binder is a `const`
parameter of callable or implementation type. A theorem declares a
[logical proof parameter](../proofs/mathematical_bindings.md#logical-hypotheses-and-machine-use)
as `Step: Alias` and receives checked evidence of that contract.

### Declaration identity

`|reflect|::CallableInfo` types a parameter identifying a machine or
requirement without permission to call it. It accepts one exact free-machine or
signature-free trait-requirement description from
[`|reflect|::callable`](reflection.md#typed-declaration-selectors); types,
conformances, runtime values, and overloaded requirement families reject, and
no default, law, or consumer may call through it. It expresses relationships
like a private callback slot's requirement, not missing-contract inference.

`CallableInfo` is a canonical static argument: two descriptions of the exact
same declaration and application are equal regardless of descriptor allocation,
display metadata, or graph-local handles. A generic declaration family and a
closed executable application stay distinct descriptions.

### Static calls

Calls through a static callable specialize to direct calls—not runtime function
values or hidden callable arguments. Pass stateful context explicitly with
normal ownership and access rules; authors build that data and select the named
callback explicitly, with no anonymous bodies or free-variable capture. For
dynamic selection, use [runtime machine values](machine_values.md), operations
records, and [some packages](some_packages.md); a closed callable type works as
a runtime parameter too.

A static selection with a closed executable application may construct or return
a machine value via callable-contract refinement, or be queried with
`address_of::<Selected<Arguments>>()` under
[address exposure](counts_and_addresses.md#address-exposure) (which creates an
entry demand, not a callable value or implicit callback selection).
[Private callback realization](../build/private_callbacks.md) stays contextual:
the exact selected requirement and destination authorize the private ABI entry
relocation, never an exposed numeric address.

### Retired spellings

Write `<machine F>` plus `requires machine F(...);` as `<const F: Callback>`
using a transparent alias `Callback`. Write `<machine F>` plus
`requires machine F satisfies Trait::member;` as `<const F: Trait::member>`.
Write a bare `machine Requirement` binder as
`<const Requirement: |reflect|::CallableInfo>`. Write
`<Order satisfies Ranked<T>>` as `<const Order: Ranked<T>>` (`satisfies`
remains for declarations and binding expressions). For a logical hypothesis,
write `<Step: Alias>` in the theorem header and pass its proof at citation. See
[theorem proof parameters](../proofs/mathematical_bindings.md#logical-hypotheses-and-machine-use).

<a id="forwarded-callback-requirements"></a>
## Inferred callable parameter types

`const F: machine` lets the compiler infer and publish a callable parameter's
type. It replaces `forwarded-static-callback-requirements` (2026-11-06),
keeping its behavior as parameter-type inference with one change noted below.

```omega
public trait ElementStep<T> {
    machine apply(item: @mutable T);
}

public machine apply_one<T, const F: ElementStep<T>::apply>(item: @mutable T) {
    F(item);
}

public machine visit_one<T, const F: machine>(item: @mutable T) {
    apply_one::<T, F>(item);
}
```

`visit_one` publishes `const F: ElementStep<T>::apply`. Neither machine
searches for implementations; callers still pass a selection bound to that
requirement.

- Passing the parameter as a static argument to an exact callee adds a
  constraint from that callee's published parameter type, substituting the
  wrapper's arguments and keeping nested parameters.
- Every use participates regardless of source order.
- Bare calls `F(item)`, matching signatures, and visible conformances are not
  origins; recursive forwarding needs an exact originating type because cycles
  cannot invent one.
- The compiler publishes the inferred type with exact substitutions, origin
  provenance, and normal visibility checks, independently of current callers'
  selections, so public consumers check it without reading the private body.
  Changing a use can change that public contract and trigger dependent
  revalidation. Inferred and authored copies normalize identically, and
  diagnostics report both the inferred type and the use requiring it.
- An authored type is the bound; uses check against it and never strengthen it
  to rescue an invalid body.
- Structural constraints from multiple uses conjoin (including nested
  preconditions, guarantees, progress, and operational permissions), and
  incompatible shapes reject.
- One parameter carries one nominal route. Uses requiring two distinct
  requirement types reject—take two parameters or a record holding both views.
  (This changes the 2026-11-06 rule allowing one binder to conjoin multiple
  nominal requirements.)

Through inference, omitted reach stays a deferred dependency, explicit empty
reach stays empty, and named ceilings stay finite bounds. Above,
`ElementStep::apply` defers reach to the selected implementation, and both
machines publish that dependency without collapsing it to empty. Termination
and suspension/blocking rules stay unchanged. This infers no callback
implementations, trait maps, boundary authority, or runtime entry predicates,
and `CallableInfo` parameters stay noncallable.

## Invocation-lifetime families

A static callable requirement may bind invocation lifetimes independently of
captured environment lifetimes. The selected body must refine the full
requirement for every admissible choice of those binders: matching creates
fresh arbitrary lifetimes, substitutes both contracts by declaration identity,
and checks parameter/result correspondence, loans, and all refinement axes
without stronger premises. Bound lifetimes match structurally; matching one
existing environment lifetime is never enough.

Each call instantiates the requirement afresh, letting sequential calls end
their context/item reborrows between calls without ending longer-lived
environment loans. A callback cannot stash an item loan into a context whose
lifetime/type contract forbids it—rejection needs no general authored outlives
syntax. Returned views keep their declared input relations; fresh instantiation
never changes which storage they refer to.

This higher-ranked rule applies only to static callable requirement families
and their selected bodies (including generic requirement members), not to
whole-conformance lifetime applications, lifetime constants, variance,
subtyping, or generic dynamic tables. Positional substitution identifies
binders; it never by itself proves universal refinement.

Type-generic callable families similarly check every admitted type alternative.
Consumers prove each demanded application fits the declared family rather than
inferring an interface from current uses. Reflection adds member-projection
obligations, not a different matching rule.

## Nested contracts and proof families

A callable type may bind its own static parameters on the signature inside its
alias. Parameters on the alias name are supplied when naming the type;
parameters on the signature are supplied when calling the callback.

```omega
data Coefficient = machine(index: Nat) -> Rat;
data StreamTransform = machine<const Inner: Coefficient>(value: Stream<Inner>) -> Stream<Inner>;

machine forward<const Schema: StreamTransform, const Selected: Coefficient>(
    value: Stream<Selected>
) -> Stream<Selected> {
    Schema::<Selected>(value)
}
```

`Inner` belongs to `StreamTransform`'s signature; `Selected` belongs to
`forward`. Each alias ends after its complete contract, and nested proof
parameters name their own aliases inside the header that declares them.

Here `Stream` is a proof-only family. Refinement is positional: renaming
`Inner` changes no contract, whereas changing its nested shape, conditions,
reach, operational/crash ceilings, or termination can. Forwarding a distinct
callable parameter uses the same refinement check. Specialization substitutes
outer selections through nested applications until executable calls are direct,
creating no runtime dictionary.

A static-machine application inside a contract instantiates a logical schema
without demanding executable monomorphization. Recursive proof-only data may
use machine binders as family indices; finite-layout data rejects them, and
binders are never stored field types. Selected arguments must satisfy the full
callable contract.

A proof family may pair a field `state: S` with a static callable parameter
`const At: Sampler<S>`. In the core rational sequence, `At` names the machine
and each sequence value carries its own state; when a theorem passes a
mathematical function as state, the sequence still uses `S` and the named
sampling machine. See
[Cauchy sequences and the Real quotient](../proofs/quotients.md#cauchy-sequences-and-the-real-quotient).

A proof carrier's telescope is its full ordered static-parameter list.
Relations choose whether left and right representatives take independent packs
or one shared pack; carrier parameters have no global relational role.
[Quotients](../proofs/quotients.md) owns family matching, laws, and lifting.
Executable machine binders do not replace mathematical function/predicate
[term binders](../proofs/mathematical_bindings.md), which elaborate to the
[selected foundation](../proofs/foundation.md) rather than machine-symbol
lookup.

`u: |proof|::Level` adds universe-level binders to generic telescopes (not
runtime integer parameters). Mathematical function values may appear as
ordinary parameters and generic value indices under their staging rules, and
logical uses of machine-shaped hypotheses accept checked term evidence under
the [logical-use contract](../proofs/mathematical_bindings.md#logical-hypotheses-and-machine-use)
without widening executable callback selection or making machine calls partial.
Checked interfaces keep logical-evidence vs executable supply, full level
telescopes, and constraints.

## Publication and assumptions

A public callable parameter's identity is its complete normalized type: a
recursively alpha-normalized structural contract, one exact nominal
requirement, or noncallable `|reflect|::CallableInfo`. Inferred types carry the
same identity obligations as authored ones, keeping structural constraints from
multiple uses without signature-based merging; closed applications keep exact
selections. Renaming parameters is stable; changing a nested contract or its
authority is not. Private nominal requirements and missing checked contract
evidence reject public review under [package boundaries](../packages/boundaries.md).

Generic axioms spend admission once on the normalized template and required
machine contract, not separately per instance; instances record selected
contract identity and the template receipt. Instance-specific trust requires an
explicit nongeneric admitted fact.
[Proof receiving policy](../proofs/contracts.md#axioms-and-receiving-policy)
owns those grants, and specialization never launders admitted premises into
proofs.

## Source spelling

Expressions pass explicit generic arguments with `::<…>`, as in
`id::<u32>(value)`, `|integer|::max::<u32>()`, and `Sensor::<29u64>::read()`.
Type applications use `Buffer<8>`, and declarations introduce parameters with
`machine id<T>(value: T)`. Reference syntax lives under
[borrows and aliases](ownership.md#borrows-and-aliases).

## Inferring operand types from a generic result

When an expected result uniquely determines an omitted type argument of a
generic machine call, use that binding to type the call's operands just as if
written explicitly: match the declared result against the expected type
(including domains), then substitute the resulting bindings into parameter
types before resolving overloads in nested calls. Undetermined parameters supply
no expected type, and competing signatures supply one only when they agree. Two
applications of the same domain form an unordered set, so their order in the
normalized result cannot decide which type argument each binds.

For example, with `machine identity<T>(value: T) -> T`, a destination of
`u8 in WireByte` fixes `T` in `identity(encode(value))`, so both it and
`identity::<u8 in WireByte>(encode(value))` pick the `encode` overload
returning `u8 in WireByte`. With `machine is_valid<T>(value: T) -> bool`, a
`bool` destination leaves `T` open, so the inner call uses ordinary
[result-domain selection](domains.md#result-domain-overloads). Inference never
searches combinations of inner overloads to make an outer call fit.
