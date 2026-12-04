# Named conformances and exact satisfaction

A trait names machine requirements and defines a record schema that holds their
implementations. A whole-trait conformance is one explicitly chosen value of
that schema. An exact machine satisfaction edge implements one requirement; it
does not satisfy the whole record or prove its other constraints.

## Data and code are independent

Named decision: `trait-requirement-subject-binding`, settled 2026-10-04.
Removing `self` separates data from code rather than changing receiver syntax.
Data declares storage, machines declare operations, traits declare machine
requirements, and named implementations satisfy those requirements. A
conformance is the checked identity and complete requirement-to-machine map of a
named implementation—neither a data declaration nor an instance.

Data never satisfies traits. A conformance has no data subject, carrier type,
implicit first type parameter, or privileged implementing type. `Self` has no
binding and is retired along with receiver `self`. Types a trait needs are
ordinary declared parameters (zero, one, or more), none with special status. An
implementation name identifies a map of machines, not a type that can be
borrowed as state; all state passes as explicit value arguments.
[Machine-valued fields](machine_values.md) can hold exact implementation
members, and [Some packages](some_packages.md) pair those values with explicit
borrowed state without attaching data to a conformance or adding a receiver.

The `no-data-code-attachment` decision (2026-10-22) also retires data-owned
machine declarations, even when every parameter is explicit. Put ordinary
operations at free or module scope, and keep trait requirements and named
implementation members under their code-owning declarations. A data type is
neither an implementation nor a machine namespace; `main` has no exception.

Data-subject conformances are not an alternate dialect. Compatibility inference,
aliases, and modes must never reintroduce them. Named implementations preserve
all behavior and safety obligations of their requirements.

## Declaration and selection

```omega
public trait Incrementable<T> {
    machine increment(counter: @mutable T);
}

public data Counter { value: i32; }

public SaturatingIncrement satisfies Incrementable<Counter> {
    machine increment(counter: @mutable Counter) {
        transition counter.value < |integer|::max::<i32>() {
            true -> raise(counter),
            false -> hold(),
        }

        machine raise(counter: @mutable Counter) {
            counter.value = counter.value + 1;
        }

        machine hold() {}
    }
}
```

The endpoint query comes from the core library under
[numeric values](numeric_values.md#core-integer-and-float-apis), not a
primitive-member alias.

Here `SaturatingIncrement` names the implementation, `Incrementable<Counter>` is
the contract, and `Counter` is an ordinary type argument. The implementation
saturates on purpose; its guard proves representability. Selecting it creates no
counter and passes no hidden argument. Another named implementation can satisfy
the same trait application with different machines. An authored implementation
supplies each member either by declaring a machine inline or by selecting an
existing one with a selection row, `Trait::member = Existing::machine;`. An
inline body declares a new machine. A selection row keeps the chosen
declaration's identity, contract, and laws without creating a forwarding machine.

Named decision: `operation-record-implementations`, settled 2026-11-09. It
supersedes `inline-conformance-members` (2026-10-16), which had retired
selection rows.
[Implementations are operation records](#implementations-are-operation-records)
defines the model. Authorized core synthesis is unchanged.

Every conformance has its own package-scoped name, visibility, binder telescope,
instantiated trait application, complete row map, laws, and provenance. It is
private unless marked `public`; neither data nor trait visibility publishes it.
Cross-package selection requires public visibility and direct-dependency
authority. A generic consumer takes an implementation as a typed static
parameter, `const Order: Ranked<Element>`, under
[typed static parameters](generics.md#typed-static-parameters). That parameter
passes an implementation, not a claim that `Element` owns or implements
operations.

Calls through an evidence binder project service reach from the exact selected
member. Omitting a reach clause on a non-boundary requirement defers to that
member's published row; writing one bounds it. The dependency keeps the evidence
binder, requirement identity, and substitutions, so two members of the same map
can contribute different rows. See
[static reach dependencies](effects.md#static-callback-reach-dependencies).

A machine requirement may introduce an implementation binder in its own generic
parameter list, including inside a boundary trait. Its chosen member must match
that ordered binder contract and satisfy the requirement for every admitted
application, not just one map. Callers pass exact implementation evidence under
ordinary static application rules; Build provider selection never fills or
replaces it. Naming a boundary trait as the argument passes
[the slot's own view](#boundary-slots-as-static-implementations), which is
source selection, not provider selection. Trait-level captured binders and
requirement-local fresh binders keep separate identities. See
[generic machine requirements](generics.md#generic-machine-requirements).

Every whole-trait use names its evidence—either a concrete conformance, a
generic evidence binder, or evidence carried by a value. Omega has no
unique-visible, most-specific, ambient-default, or attached-machine search.
Overlapping blanket and specialized conformances coexist because callers select
explicitly. Another package can declare its own named map, but cannot add,
replace, or duplicate rows in an existing one.

A Build provider row selects a realization, not conformance evidence. It cannot
fill a generic evidence binder, choose a trait-backed token, or make a visible
conformance implicit. When a proof-static binder selects a token-bearing
requirement, specialization keeps that exact implementation map; provider
planning may later realize its boundary rows without altering the selection.

A package-local
[native binding](../build/foreign_bindings.md#build-owned-native-binding) backs
one exact boundary requirement without a bodyless
`machine ... satisfies ... via ...` forwarding declaration. It neither creates a
named implementation map nor discharges laws or runtime operation-record laws.
Complete provider schema coverage and exact requirement contracts still apply;
checked adapters stay ordinary named implementations with real bodies.

The same explicit selection supplies operations and checked laws for computed
static indices. A generic consumer needing commutativity takes an ordinary
conformance binder whose trait carries that law for the chosen operation. The
compatibility prover consumes that exact evidence; it never searches for an
algebra or guesses one from punctuation.

[Stable index identity](../proofs/contracts.md#stable-canonical-index-identity)
keeps selected operations and applications intact. Only fixed core-operation
rules simplify open canonical keys. Selected user laws—including inherited laws,
literal connections, and distributivity—prove compatibility instead. Adding a
valid law never disables another proof or changes canonical rewriting rules.
Changing an operation or a published trait contract still has its ordinary API
and dependency effects.

Conformance selection uses canonical identity without heuristic theorem search.
Once a record is explicitly supplied,
[same-family record transport](../proofs/contracts.md#exact-matching-and-evidence-transport)
can admit it at a compatible indexed application of the same schema. Transport
checks the full record while keeping its selected operations and requirement
bindings; it neither searches for another implementation nor merges canonical
keys. Generic conformances and checked adapters stay available for real
adaptation, but authors do not need forwarding declarations just to cross
compatible indices.

Generic conformances own their telescopes independently of data declarations.
Select one with a nested application supplying every type, const, and
static-machine argument explicitly; expected shape and visibility never infer
them. Lifetime elision applies only at application sites under the rule below.
Proof-only and runtime-capable implementations share this model: their
requirements decide execution and erasure, and having no data subject never
excludes an implementation from dynamic selection.

A declaration targeting a lifetime-parameterized trait writes every lifetime
slot explicitly, in trait declaration order, using its own in-scope binders.
Repeated selections are valid. The application stores alpha-normalized
declaration-order ordinals for checking and substitution across direct and
inherited requirements. Resulting schemas and fields keep their real lifetime
arguments and obligations; unused constructor binders add no hidden value
identity, and renaming a binder changes nothing. This application mapping is
distinct from an exact satisfaction edge's private-binder equality partition.

At a later conformance application, lifetime elision succeeds only when ordinary
call-site borrow constraints pin down one unique complete mapping. Zero or
conflicting mappings reject; explicit mappings must satisfy the same constraints.
The resolved mapping carries through every schema application, selected
operation, and obligation that depends on it. Whole-conformance lifetime
applications have no lifetime constants, higher-ranked argument selection,
general outlives bounds, variance, or subtyping; adding any of those would
require revisiting this rule. Separately, a requirement member's
invocation-lifetime family and its chosen body obey
[universal callable matching](generics.md#invocation-lifetime-families), not just
ordinal application mapping.

A constructor's telescope controls how applications check, without attaching
extra identity to the resulting value. Changing that telescope can break source
applications, and changing lifetime binders can make elision ambiguous, but two
successfully constructed equal records are still the same value. Compatibility
reports separate constructor-interface changes from resulting-value changes. A
selected runtime-bearing field creates an exact static realization dependency
under [component publication](../build/component_publication.md); proof-only
evidence keeps its proof dependency without pinning runtime code.

## Implementations are operation records

Named decision: `operation-record-implementations`, settled 2026-11-09;
[the design draft](../../drafts/designs/operation_record_implementations.md)
records the migration. A trait declares named callable requirements—whose
identities are preserved—plus an ordinary record schema holding one selected
operation per requirement and any explicitly declared ordinary fields. An
implementation is simply a value of that schema. A `satisfies` block constructs
a named one; ordinary code may also build, pass, project, and return these
values, including from compile-time evaluation. There is no separate
implementation-map value model. References in this chapter to maps, rows, and
evidence binders describe these values under their declaration syntax.

```omega
const WireCodec: Codec<Message> = Codec {
    encode: (|lib_a|::encode satisfies Codec<Message>::encode),
    decode: (|lib_b|::decode satisfies Codec<Message>::decode),
};
```

Named decisions: `operation-record-source-forms` and
`implementation-telescope-identity`, settled 2026-11-11. Member declarations
generate record fields mechanically:

| Declaration | Record contents or obligation |
| --- | --- |
| `machine member(...) ...;` | A callable selection bound to that named requirement, even if resultless or used to establish a theorem. |
| `field: Type;` | An ordinary value of the declared type. |
| `field [erased]: Type;` | An ordinary value of that type with no runtime storage; erasure does not determine identity. |
| A schema `requires` clause | A validity constraint on the assembled record, not an implicit callable field. |

Trait schemas accept ordinary record-field syntax and declaration-level
`requires` constraints, with field dependencies checked like any dependent
record. There is no separate law or lemma declaration kind, and the compiler
never classifies members by name, resultlessness, body, or runtime erasure. For
example, `Trait::positive = proof_machine;` selects a machine when `positive` is
declared with `machine`; it never silently fills a proof-irrelevant field.

Fields from `machine` requirements hold
[static callable selections](machine_values.md#static-callable-selections).
Their requirement bindings preserve requirement-routed calls, token binding, and
domain access routes. These fields carry their named requirement types, and a
literal accepts only a selection already
[bound to that requirement](#binding-a-machine-to-a-requirement); putting a
machine in the field does not bind it. Selection stays explicit: constructing or
importing an implementation creates no ambient default.

An ordinary field typed as a
[structural callable](machine_values.md#callable-types-and-construction) works
differently: it asks for that callable contract rather than a new nominal route.
Both trait schemas and ordinary data records allow these fields. Initializing
one from a projected requirement-bound selection checks contract refinement and
keeps the chosen machine and its original route without rebinding it or building
an adapter. The destination field name never authorizes calls through a new
requirement. If the destination instead declares a `machine` requirement, the
binding and no-rebinding rules still apply, even for pure operations with
matching behavioral contracts.

A proof argument may cite the projected callable under the
[invocation, storage and evidence rules](machine_values.md#invocation-storage-and-evidence).
Forwarding keeps the callable's own evidence, not every law of its enclosing
implementation record. Destination schema constraints and separately stored
evidence must still be proved for the exact final selections under
[record construction](#construction-and-inherited-fields).

An explicitly typed mathematical-evidence field follows the general
[logical-evidence application](../proofs/mathematical_bindings.md#logical-hypotheses-and-machine-use)
rule, in both trait schemas and ordinary records. A cited machine supplies its
checked guarantee at the expected evidence type over the full admitted parameter
family, with every premise discharged under exact subject and operation
substitution. This neither stores a callable selection nor invents a satisfaction
edge. Evidence about one encoder never justifies another merely because their
signatures match. Logical evidence cannot replace execution, mutation, ownership
transfer, or authority; resultlessness and empty effect ceilings do not make a
machine eligible. Record construction cannot assume the constraint it is trying
to prove.

### Resulting-value identity

A value's identity consists of its schema application plus its canonical
relevant field values, uniformly for empty and generic implementations. Neither
a constructor's name nor an unused constructor argument adds identity or grants
authority. For an empty `Tag`, `Choice<0>` and `Choice<8>` constructing `Tag`
produce the same value—including as static arguments—and two differently named
empty `Tag` constructors also produce the same value. If `Choice<N>` constructs
`Tag<N>` instead, the schema arguments distinguish `Tag<0>` from `Tag<8>` even
with no fields. This never erases data-type indices, selected machine
applications, or carried lifetime and custody obligations.

To distinguish two values, add a schema parameter or an ordinary relevant field
rather than relying on a brand keyword or hidden constructor identity. A wrapper
distinguishes wrapper values only; projecting the underlying operations subrecord
drops the wrapper's distinction. An identity field does not turn a value into an
unforgeable capability.

Separately declared machines are distinct selections even with identical bodies,
and an inline member always declares a new machine. Evidence identity follows
its type: strict proofs of the same complete proposition are proof-irrelevant,
relevant mathematical witnesses keep their identities even when erased, and
callable selections keep their declaration/application and requirement-binding
identities. Proof-relevant `Identity` evidence is never silently made strict,
and does not automatically store the machine that proved it. Value identity,
artifact dependencies, and admission provenance stay separate: canonicalizing
equal values never drops the dependencies of evidence that was used. Consumers
can index a type by an operations subrecord while passing explicit evidence
separately.

### Construction and inherited fields

Construction proves every field obligation and schema constraint against the
exact final selections. Replacing an operation invalidates dependent evidence
and constraints, which must be repaired under ordinary invariant-window rules
before the record is used again. Projecting one callable never exports
guarantees that depend on other fields. Ordinary fields add no implicit receiver
or captured environment—calls still pass all state explicitly. One schema serves
both static and runtime use: a static schema parameter, `const Order: Ranked<T>`,
exposes exact selections for specialization, while a runtime value holds
callable descriptors under their checked envelopes. A record holding an open
generic callable family cannot materialize at runtime until that family closes.
The normalized field type records whether its contract is
[open](effects.md#open-callable-contracts); refining the record supplies the
finite bounds that runtime construction checks, and omission is never
reinterpreted from context. Contracts stay per operation.

A default computes only over already-selected prerequisite operations—never over
the record being built—and captures nothing; a default that needs runtime
siblings takes the record or context explicitly. Inheritance contributes fields
by originating declaration: inheriting the same originating member twice yields
one field, whereas distinct origins stay distinct even with the same short name.
Inheritance never merges parent implementation values automatically. Construction
provides exactly one final value per field; an originating declaration's
qualified name serves as a field label, with its short name allowed as shorthand
when unambiguous. For instance, `Base::encode: left.encode` selects the
already-bound field directly without rebinding it. Conflicting defaults require
explicit initialization; parent order never picks a winner. The checker verifies
all evidence against the finished record, not operations discarded during
construction.

Transparent refinements act as domains over the record, and adapters are checked
record-to-record transformations. Operator tokens stay bound to named
requirements: static selections drive operators, while runtime records use
explicit field calls. Build may consume a computed record while still checking
exact slots, realizations, and admission separately; packing a selection into a
record registers no provider and grants no satisfaction, establishment, or
cleanup authority. Related types stay explicit parameters and hidden types use
[`some`](some_packages.md); Omega has no associated-type syntax.

## Boundary slots as static implementations

Named decision: `boundary-slot-implementation-views`, settled 2026-11-10.
When a boundary trait inherits an ordinary trait, the boundary trait exposes a
static implementation value of that parent whose operations are the slot's own
boundary requirements. Generic code taking an implementation accepts the slot
just like any other implementation:

```omega
boundary trait TimeObservation {}

trait ClockOps<S> {
    machine now(state: @mutable S) -> u64
        reaches TimeObservation;
}

boundary trait WallClock: ClockOps<NoState> {}

machine stamp<S, const C: ClockOps<S>>(clock: @mutable S, entry: @mutable Entry) {
    entry.at = C::now(clock);
}

stamp::<NoState, WallClock>(@mutable none, @mutable entry);

const RealClock: ClockOps<NoState> = WallClock;       // the same value, named
stamp::<NoState, RealClock>(@mutable none, @mutable entry);

stamp::<SimClock, Simulated>(@mutable sim, @mutable entry);     // an ordinary implementation
```

**Which parent.** The view projects an exact ordinary-parent application that
the boundary trait declares, directly or transitively. A trait with matching
signatures that is not a declared parent rejects, and the compiler never
searches for an implementation. If several declared parent applications fit, a
type annotation picks one that the declaration already names. That annotation
creates no [binding](#binding-a-machine-to-a-requirement); the inheritance
clause is the declared edge.

**A static value.** Code may pass the view as a static argument, bind it to a
`const`, forward it, store it in a static record field, or project a member.
Every use keeps the slot route. The view never materializes at runtime: building
a runtime callable or runtime operation record over a boundary operation
requires an authored local proxy machine under
[component boundaries](machine_values.md#representation-and-component-boundaries),
so the boundary call keeps its calling plan and code-lifetime obligations.

**Identity.** The value identifies the boundary slot, the parent application,
and the inherited member mapping. Two slots viewed as the same parent are
different values even if Build picks the same provider for both; aliases of one
view are one value. The chosen provider is not part of the value—it remains a
realization, artifact, and admission dependency under
[provider selection](../build/provider_selection.md). Swapping the provider
keeps `stamp<NoState, WallClock>` the same application with the same guarantees,
though its runtime results may vary within the slot's contract.

**Calls.** Calling a projected member creates the same boundary demand as
calling the slot directly via `WallClock::now(@mutable none)`. Naming,
forwarding, or storing the view reaches nothing.

**Contract.** Projected members carry the slot's full published contract: reach,
crashes, suspension, blocking, guarantees, and write frame. An application over
the view receives that contract, never a narrower fact from a chosen provider.
Every parent requirement must therefore be valid as a boundary requirement, with
`reaches` written under [open callable contracts](effects.md#open-callable-contracts);
inspecting a provider never closes an inherited open contract. Because a written
reach is a ceiling, an ordinary implementation of the same parent may publish
less, and applications over it receive what it publishes.

**Laws.** The view carries the parent's full law and evidence obligations tied
to the slot. Provider supply discharges them under ordinary checking and
admission rules; forming the view grants no trust or authority. If the parent
has a relevant witness field whose identity the slot's public contract does not
fix, the view is unavailable—the compiler never inserts a provider-private
witness.

The parent's signature is the slot's signature. The state parameter above comes
from picking `ClockOps<NoState>` as the slot's interface, not from the view
itself. Consumers needing a different signature still write an ordinary
implementation that calls the slot; the view only eliminates forwarding bridges
that change nothing.

## Complete row identity

Body composition (`requires Parent;`) and header composition (`: Parent`)
normalize to the same inherited requirement edge, with headers also supporting
generic applications. The referenced trait sets the edge's role: boundary
parents contribute service reach, while ordinary parents contribute contracts
without service identity. An ordinary trait cannot inherit a boundary parent;
the child must be a boundary trait too. Expansion keeps each inherited
declaration's identity.

Each inherited requirement overload produces one key:

```text
(declaring trait, complete normalized requirement overload)
```

That overload key includes its parameter signature and complete normalized
declared [result-domain set](domains.md#result-domain-overloads), regardless of
operator ownership. For an explicitly finite generic method family, concrete
executable rows also carry the
[canonical value tuple](../terminal-psi/dynamic_dispatch.md#finite-generic-method-families).
One selected conformance covers the entire declared roster; a generic member can
supply its checked specializations without writing separate per-width methods,
without allowing arbitrary generic virtual methods or partial coverage. A short
member name is never a row identity. Each row must appear exactly once, supplied
by a checked member in the implementation, that overload's instantiated default,
or an authorized synthesized member with its rule and evidence. Missing rows
without defaults and duplicate rows both reject. Default bodies call sibling
requirements through the same selected map.

An inline member is an ordinary machine with its own identity that supplies one
exact requirement overload. When inherited names or overloads collide, its
signature and exact `satisfies Trait<...>::member` edge identify the target;
ambiguity rejects instead of picking by visibility. Every member must refine the
requirement's complete [machine contract](machines.md#substitution), not just
its value signature. A forwarding body owes the same proof, ownership, and
operational obligations; forwarding never equates the member with its callee,
transfers the callee's establishment authority, or erases trust dependencies.
Optimizations may inline a call or share code only while preserving these
identities and contracts, and correctness never depends on those optimizations.

Public conformance selection may reference private realization identities. A
value whose descriptor holds private evidence can be used through its packaged
interface, without letting callers name or reselect that evidence.
[Dynamic dispatch](../terminal-psi/dynamic_dispatch.md) defines the descriptor's
runtime layout and custody.

## Exact requirement edges

`machine ... satisfies Trait<...>::requirement` implements only that one
requirement, and a machine may declare at most one such edge. It can serve
provider selection, a trait or boundary operator requirement, an establishment
route, or a proof citation without satisfying a whole-trait bound. Runtime
selection uses machine values, not `dyn`, and the selected machine must still
meet a compatible callable contract. An optional `as Name` labels a
requirement-local satisfier group without creating an independently selectable
conformance or standalone visibility; in a whole-conformance selection position,
`as Name` instead refers to an already-declared map. Neither form selects an
overload.

Inferring a wrapper's
[callable parameter type](generics.md#inferred-callable-parameter-types) never
infers an implementation edge or a named conformance map; it only records the
type the caller's explicitly supplied selection must match.

The edge's explicit trait application binds the contract's parameters. Any
realization parameter appearing in that application—even inside a compound
argument—specializes the contract instead of adding an invocation parameter. The
remaining telescope matches the requirement's invocation telescope under
[universal callable matching](generics.md#invocation-lifetime-families). This
never infers a trait application from a data type or relaxes parameter, result,
effect, or proof refinement.

[Test-group registration](../build/testing.md) names one exact requirement and
gathers its checked package-local satisfiers as independent test roots. It never
selects a whole conformance, demands sibling implementations, or adds ambient
search to ordinary calls. One trait may hold several group contracts; inherited
member paths keep their original requirement identity instead of forming new
groups by spelling.

An ordinary direct token-bearing machine owns its own body and does not become a
requirement just because it carries an operator token. A satisfaction edge
cannot supply its body or replace its declared implementation. See
[operator supply](expressions.md#executable-supply).

Any signature-free requirement path must resolve to one exact overload without
consulting visible or selected satisfiers; if multiple overloads share that
path, the reference rejects. Because there is no general signature-free
overload-selection syntax, requirements used in those positions need distinct
names. Adding an overload can therefore break domain routes or static-machine
binders in downstream packages; compatibility diagnostics name both the changed
declaration and the ambiguous uses. Exact-edge lifetime applications follow
[foreign binding identity](../build/foreign_bindings.md).

Dedicated operator, indexing, and cleanup syntax never triggers ambient
conformance search. Meaning comes strictly from operand types, declared
qualification, an exact proof-static selection, carried evidence, or a sealed
language route. [Domains](domains.md) govern result-domain overload selection;
selecting a law conformance cannot establish a routed qualification on its own.

## Binding a machine to a requirement

Named decision: `explicit-requirement-binding`, settled 2026-11-10.
A machine becomes a selection bound to a requirement only where source code
explicitly creates the binding. Exactly three forms do this:

| Form | The machine's body |
| --- | --- |
| A declared edge, `machine issue(...) satisfies Issues::issue { ... }`, or an inline member of a `satisfies` block | Checked as a conformer of that requirement, under the invocation context the requirement supplies. |
| A selection row, `Trait::member = Existing::machine;` | Not rechecked. Attaches a route to a machine already valid on its own. |
| A binding expression, `(clear satisfies A::clear)` | Same as a row; evaluates to the bound selection value. |

Fields, generic arguments, results, and assignments accept an existing binding,
but an expected type never creates one.

```omega
machine clear(item: @mutable u32) { item = 0; }

const clear_a = (clear satisfies A::clear);
const clear_b = (clear satisfies B::clear);

clear(@mutable x);        // direct
clear_a(@mutable x);      // through A::clear
clear_b(@mutable x);      // through B::clear

machine run<const F: A::clear>(item: @mutable u32) { F(item); }

run::<clear_a>(@mutable x);                    // accepted
run::<(clear satisfies A::clear)>(@mutable x); // accepted
run::<clear>(@mutable x);                      // rejected: `clear` is not bound
```

**What a binding checks.** The requirement application must resolve
unambiguously under normal visibility and dependency rules, and the machine must
refine the complete requirement—parameters, results, preconditions, guarantees,
effects, progress, ownership, and resource relationships—across every admitted
application of any remaining generic or lifetime family. Matching signatures
alone are not enough.

**What a binding produces.** A binding yields a static callable selection that
invokes through that requirement, creating no wrapper machine and leaving the
machine itself unchanged. A row or expression attaches no edge to the machine
declaration: only the resulting value carries the binding, so later uses of the
bare machine name remain unbound. A bound selection's identity is the machine
selection paired with its route. Binding the same machine to the same
requirement twice yields one value; the site, alias name, and proof derivation
are not part of its identity. Binding the same machine to two different
requirements yields two non-interchangeable selections.

**The route is kept.** Copying, projecting, returning, or widening a bound
selection to a structural callable type preserves its route; a wider type may
hide guarantees, but never turns a routed call into a direct one.
[Record transport](../proofs/contracts.md#exact-matching-and-evidence-transport)
keeps it too: moving a selection to a provably equal application of the same
requirement keeps it bound to that requirement without creating a new binding or
rebinding.

**What may be bound.** The operand of a row or binding expression must be a
plain machine declaration the author can select, with its static arguments.
Parameters, fields, handed-in values, and declared conformers (which are already
bound) all reject—there is no rebinding. To expose a handed selection under
another requirement, write an ordinary adapter machine that calls it and bind
that adapter so the new identity stays visible. `|reflect|::callable` accepts
the same operands.

**One declared requirement per body.** Every machine declares at most one
requirement, and each inline member has one. A machine serving several
requirements stays plain and is bound to each via rows or binding expressions.

**A conformer's name is its routed entry.** A machine with a declared edge has
no separate direct entry: calling it by name or through a value always routes
through its requirement. Such a machine cannot be more visible than its
requirement, preventing a public machine from exposing a private route. A
declared conformer of a boundary requirement cannot be called by name at all; it
is reached only through its provider slot.

**No authority after the fact.** Rows and binding expressions grant nothing to
the machine's body. A machine relying on a requirement's authority without
declaring that edge rejects at its own declaration; binding it later cannot fix
it.

**No establishment by binding.** Binding attaches no domain to a result. A
checked conformer issues a domain by writing `+D` in its declared conformer body
under [domain casts](domains.md#domain-casts). A machine bound via a row or
expression satisfies an issuing requirement only by returning evidence it
already holds. Signature-only establishment belongs strictly to boundary supply,
which has no body for a cast.

Binding creates no storage claim, object access, callback registration, or
provider selection. An implementation record must still prove its laws for the
installed operations, and building one activates no operator syntax and
registers nothing with Build.

## Transparent refinements

When a provider's contract differs from a requirement, use a checked refinement
or adapter; Build admission creates no conformance evidence.

```omega
public trait LocalLogger = Logger {
    machine *
        reaches none
        suspends false
        blocks false;
}
```

A refinement states a structural bound on an existing base conformance, not a
new nominal target. A machine cannot `satisfies LocalLogger`; instead, a static
evidence binder requires `LocalLogger` and accepts any explicitly selected
`Logger` conformance whose full contract fits.

`machine *` applies to all current and future base requirements, while a
targeted clause names one exact requirement. Unmentioned requirements and
contract axes inherit from the base. Refinements may only tighten obligations or
strengthen guarantees, never widen permitted behavior. Multiple refinements
combine by an order-independent meet and expand before normalization and
fingerprinting.

Unlike ordinary machine contracts, omission inside a refinement means
inheritance. `suspends false` and `blocks false` remove those possibilities;
crash refinement may disprove inherited route predicates. `reaches none` means
empty reach. `reaches _` introduces an independent abstract row for that
requirement under the inherited reach ceiling—it neither correlates separate
requirements nor widens a finite inherited ceiling. When a non-boundary base
requirement omits reach, its selection-dependent row stays open, and static uses
propagate it under [deferred requirement reach](effects.md#deferred-requirement-reach).
This refinement-local form introduces neither an authored row parameter nor an
installation requirement's `reaches <= Bound` declaration.

## Core equality acquisition

Compiler-synthesized core conformances expand to ordinary checked machine
bodies, and an explicit member overrides synthesis. User traits never gain
compiler synthesis from their name or an empty block.

`Equatable<T>` defines equality machines over explicit `T` arguments, supplied
by a named implementation. The sealed core operator route chooses at most one
operator-facing implementation for an operand signature—that is operator
selection, not a conformance owned by the operand's data. An explicit concrete
operator wrapper can choose the implementation, as shown in the
[operator guide](../../language_guide/chapter_14_traits.md#operator-requirements).
There is no ambient search. Other mathematical relations use separately named
contracts and implementations without competing for operator syntax.

These rules govern value `==` and explicit equality calls in both executable
code and propositions. Mathematical identity is written as
[core identity](../proofs/contracts.md#data-identity-in-facts). Two independent
checked bridge laws link a chosen comparison to mathematical identity; both
[evidence traits](../proofs/contracts.md#equality-bridges-and-comparison-facts)
inherit the comparison from `Equatable<T>` and add a theorem about it. The
evidence must bind the exact comparison row selected at the use, including its
generic application—naming another conformance for the same carrier does not
connect their equality operations.

Primitives and payload-free sums acquire equality implicitly. Records and
payload-bearing sums require an explicit named conformance. Adding a payload
case removes a sum's implicit route, so existing equality uses must then supply
that declaration. Domain membership follows its own tag and domain rules, not
`Equatable`.

Structural synthesis compares record fields, or sum tags followed by the active
case's payload. Every field must be a scalar primitive, a payload-free sum, text
compared by byte content, or covered by an explicitly selected equality
implementation; recursive structural synthesis rejects. Both operators and the
callable equality wrapper share the selected member's semantics. Synthesized
bodies are transparent to proof checking under ordinary invocation admission, so
true comparisons expose their component comparisons and sum-case guards.
Synthesis derives each identity bridge only from matching component evidence: it
grants neither blanket substitution for aggregates containing floats nor
automatic totality for arbitrary user comparisons. Additional core law synthesis
requires explicit catalog support; an empty implementation of a new trait never
gets it by name. [General reflection](reflection.md) lets authorized authors
generate ordinary checked member calls without expanding the sealed synthesis
catalog, inventing missing law evidence, or exposing raw quotients.

See the [trait guide](../../language_guide/chapter_14_traits.md) for static
bounds, inline implementations, and runtime machine-value examples.
[Relations and quotients](../proofs/quotients.md) use the same named-map
identity for law selection.
