# Machines as runtime values

Programs can store named machines in ordinary data and choose which one to call
at runtime. A callable field publishes the complete contract its caller may rely
on. Operations records carry runtime-selected operations alongside
[some packages](some_packages.md), while state stays in ordinary explicit
arguments.

<a id="named-structural-callable-types"></a>

## Callable types and construction

Write a structural callable signature as the entire right-hand side of a
[transparent data alias](generics.md#transparent-type-aliases). Use that alias
name wherever the signature is needed: parameters, results, fields, locals,
container elements, and generic arguments. A signature nested inside another
signature also uses an alias. The alias names a type; supplying a named machine
selects the code.

```omega
data Counter { value: u64; }
data ClearCounter = machine(counter: @mutable Counter) reaches none;
data CounterValue = machine(counter: @Counter) -> u64 reaches none;

data CounterOps {
    clear: ClearCounter;
    value: CounterValue;
}

machine clear(counter: @mutable Counter) { counter.value = 0; }
machine value(counter: @Counter) -> u64 { counter.value }

let operations: CounterOps = CounterOps { clear: clear, value: value };
let current: u64 = invoke operations.value(@counter);
```

The alias's semicolon ends its complete signature and contract. Its parameter
names bind the callable's formal arguments, and `result` names the callable's
result. A machine returning the alias writes its own clauses after the alias
name.

```omega
data ByteReader = machine(offset: u32) -> u8
    requires offset < 256
    reaches none;

machine open_reader(ready: bool8, reader: ByteReader) -> ByteReader
requires ready
{
    reader
}
```

A caller proves `ready` when calling `open_reader` and proves `offset < 256`
when invoking the returned reader. Lifetime binders and ordinary `requires`,
`ensures`, reach, invocation, suspension, blocking, crash, progress, resource,
and custody contracts keep their normal meanings. A runtime callable has a fixed
finite service ceiling that its type must state: `reaches none` means empty,
while omitting `reaches` produces an
[open callable contract](effects.md#open-callable-contracts). Declaring an alias
for an open contract is valid; the compiler expands the alias and checks each
use site. Static selections may use an open contract, whereas runtime uses
require a finite reach ceiling—even through another alias or inside a container.
Omitted `crashes`, `suspends`, `blocks`, and `terminates` take their uniform
safe defaults everywhere (never crashes, never suspends, never blocks, and
terminates).

For example, `data Predicate<Value> = machine(value: Value) -> bool8;` names an open
contract. `const Accept: Predicate<u8>` accepts a statically selected machine
and keeps its effects when called. The compiler rejects a runtime parameter
`accept: Predicate<u8>` because the contract leaves its reach ceiling open.
Naming the signature preserves its structural identity and all of its
obligations.

In a callable-valued context, naming a machine selects one exact closed
declaration application. A qualified member of a named implementation is
eligible when the conformance is named explicitly and ordinary resolution fixes
the overload and all static arguments. The compiler never searches for a unique
visible implementation or implicitly converts a whole trait. A runtime callable
must close all type, machine, and evidence arguments when constructed. Existing
explicitly finite value families keep their declared coverage under
[Terminal dispatch](../terminal-psi/dynamic_dispatch.md#finite-generic-method-families).

An [executable equation](../proofs/mathematical_bindings.md#executable-realization)
can supply a callable under these same checks, including its full `requires`.
Neither a partially applied mathematical term nor a standalone boundary
assumption supplies an entry. Calls through the value use the callable
contract even if the chosen implementation is transparent.

Constructing a callable value proves ordinary
[contract refinement](machines.md#substitution): the selected body must accept
every input the callable contract allows, provide its guarantees, and stay
within its operational, resource, and custody bounds. The checker substitutes
any static callback or conformance-member reach dependencies before testing a
closed selection against the destination's finite ceiling. Constructing the
value does not execute the body. A machine value holds only code selection and
retained contract evidence—never an implicit state capture, receiver,
allocation, raw address, or new authority. Ordinary initialization must supply a
callable; Omega has no null or default callable and no unchecked
integer-to-callable cast.

## Invocation, storage and evidence

Invoking a runtime machine value uses explicit `invoke` syntax:
`invoke callback(arguments)` or `invoke record.operation(arguments)`. Bare call
syntax `name(arguments)` is reserved for static calls (named machines, nested
machines, qualified declarations, and `const` static callable parameters):
calling a runtime machine value without `invoke` rejects, and applying `invoke`
to a bare static machine declaration rejects. The callee expression of `invoke`
is any runtime value expression of callable type (such as a local, parameter,
field projection, array element, or parenthesized call result like
`invoke (open_reader(true, reader))(0u32)`), evaluated before its authored
arguments left to right. Reading a field from a record passes no implicit
receiver argument; dot syntax remains strictly field access and `invoke`
performs the indirect call. Terminal `transition` arms may also use
`invoke callee(arguments)`, and
[call-site acknowledgements](effects.md#call-site-acknowledgements) apply as in
static calls.

Each `invoke` call uses the value's current callable contract and exact
argument-to-result mapping. The call proves current preconditions and access
obligations, propagates permitted effects and progress, and yields checked
postconditions and returned-borrow origins. Calls may pass zero, one, or
several state arguments.

A runtime parameter, local, or pattern binding of callable type cannot share a
spelling with a visible same-file or nested machine declaration
([bindings and arrivals](state_contracts.md#bindings-and-arrivals)), so bare
machine selection in a callable-valued context never collides with a runtime
callable binding.

Every call — whether through a direct name, a known callable selection, an
unknown callable, or an abstract requirement — uses only its declared contract
under [explicit call contracts](state_contracts.md#explicit-call-contracts).
Optimizer target prediction or the existence of a single implementation never
grants extra proof premises. The compiler never silently narrows an originating
interface from a selected body's requirements.

A member extracted from the record returned by
[`Provider::get`](../build/component_publication.md#owned-runtime-providers)
also carries a borrow of the installed owner. A code-only shape cannot erase the
backing code's lifetime. Forwarding that member through a helper or storing it
for later use keeps the loan live until its last use.

Forwarding, reassignment, control-flow joins, fields, and containers preserve
the selected code and its contract evidence. A known selection may narrow the
operational envelope only through
[retained checked evidence](effects.md#known-dynamic-selections); unknown
selections use the declared ceiling. At joins, possible demands union and
guarantees intersect. A reusable body cannot treat one caller's stronger facts
or an optimizer's target prediction as an unconditional promise.

<a id="bundle-evidence-field-type"></a>

For a field `step: NonzeroIsPositive`, `invoke laws.step(value)` invokes the
selected machine. In a proof argument, `use_step::<laws.step>(value)` cites its
checked evidence for the complete aliased implication without `invoke`. Storing
the field requires
ordinary callable refinement. At citation, the caller proves the premises for
the actual argument and checks the evidence against every selection still
possible at that point. A citation runs no callback. Any guarantee conditional
on normal return or a storage change keeps that condition. Reassigning a field
replaces its selection and the evidence available from it.
[Logical hypotheses](../proofs/mathematical_bindings.md#logical-hypotheses-and-machine-use)

A code-only value is copyable when its qualifications and custody allow. Copying
it neither borrows nor extends the lifetime of any state argument, though code
lifetime and replacement dependencies still apply. A record containing mutable
state references follows those references' multiplicity, not the copyability of
its callable fields.

Operations records are ordinary records whose fields are checked independently.
Mixing compatible machines from different named implementations is legal unless
a published record predicate or explicit evidence ties them together. Supplying
every field does not prove cross-operation laws, matching allocators, or a
shared implementation identity—those relationships must be stated and proved.
Static trait guarantees do not transfer onto a record that omits them. A trait's
[schema](conformances.md#implementations-are-operation-records) contains
requirement-bound callable fields for its machine requirements, ordinary values
for its explicitly typed fields (including structural callables and evidence),
and validity obligations for its constraints. Construction checks each member
against its declared type and never converts a resultless machine member into
proof-irrelevant evidence.

Placing a requirement-bound selection into a structural callable field keeps its
original invocation route; it gains no requirement identity from the destination
record or field name. This is ordinary value construction, not `satisfies`
rebinding or a generated wrapper. Runtime selection needs no extra state record:
pass explicit state arguments only when the operation needs state.

[Same-family record transport](../proofs/contracts.md#exact-matching-and-evidence-transport)
can also admit a requirement-bound callable at a provably equal application of
the same requirement. It keeps its machine and stays bound to that requirement,
and dependent evidence refers to that actual selection. Runtime descriptors are
reused only when representation and calling shape match; this is not a
wrapper-generating conversion.

Callable addresses do not automatically supply executable equality, ordering,
hashing, or proof identity. Synthesizing a conformance requires its published
derivation; the compiler never compares descriptors or hidden witness tags as a
shortcut.

In proposition contexts, a call must independently pass ordinary proof admission
rules. A stored callable's signature or empty effects prove neither totality,
termination, mathematical identity, nor a rewrite law.

## Static callable selections

A static callable selection records an exact
machine declaration, its supplied static arguments, its complete contract, any
remaining generic parameters, and any binding to a named requirement. It may
appear as a field of a static record, a static argument, or the result of
compile-time evaluation. As a canonical static atom, its identity is the
declaration and static application—never an address, generated code, body
comparison, or behavioral equivalence. It has no runtime representation: a
consumer taking the record as a static parameter calls the selected declaration
under its exact published contract, projecting reach, suspension, blocking,
crash, termination, and result relations per selected field.

The same record schema may materialize at runtime, where each callable field
becomes the descriptor above and ordinary fields keep their normal
representation. Erased fields occupy no runtime storage. Materialization
requires closing every selection's static arguments and establishing a finite
published envelope; an open generic family has no descriptor.
[Implementations](conformances.md#implementations-are-operation-records) are
records of these selections and their explicitly declared ordinary fields.

## Static and runtime selection

A `const` parameter of callable type selects a declaration statically under
[typed static parameters](generics.md#typed-static-parameters). It remains
eligible for specialization and direct calls and is not a runtime parameter. The
same closed callable type may instead type an ordinary runtime parameter. A
runtime callable never becomes a static generic argument just because an
optimizer predicts its target. Explicit generic instantiations produce callable
values once their static arguments close. Their callable contracts use the
checked application's substituted
[operational dependencies](effects.md#static-callback-operational-dependencies),
and construction still proves refinement against the destination callable type.

Machine values let consumers share code across runtime choices; generics let
consumers specialize, and programs can combine both. Neither spelling promises
inlining, exact body counts, or a specific indirect-call cost.

## Representation and component boundaries

The baseline representation is an indirect callable descriptor with a fixed
contract and calling shape, with no semantic global roster of assigned machines.
Adding an admissible target changes neither the callable type nor any holder's
layout. Native descriptor encoding is target-owned; Omega promises no raw
pointer representation, word count, or immunity to indirect-call mitigations.

Closed-world reachability, resource checking, and devirtualization still apply.
An optimizer may prove a target set and emit direct calls or finite dispatch,
but that set is optimization evidence, not source type identity. Optimization
must keep the same contract, argument correspondence, costs, and code
dependencies.

Local callable descriptors use within-artifact calling conventions and never
cross an independently replaceable component boundary as unchecked pointers. Use
boundary requirements with their `CallPlan`/`StatePlan`, and wrap them in a
local proxy machine when a local callable interface is needed. Code retention,
outstanding borrows, and era custody follow
[component publication](../build/component_publication.md). Omitting a global
roster does not make replaced code or state safe to unload while values still
depend on it.
