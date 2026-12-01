# Machines as runtime values

Named machines can be stored in ordinary data and selected at runtime. A callable
field publishes the complete contract its caller may rely on. Operations records
replace runtime trait selectors; state remains ordinary explicit arguments.

Ratified 2026-11-06 together with [some packages](some_packages.md). All `dyn`
source forms, including captured `dyn Trait<_>`, are retired. Static traits,
named conformances, proof laws and `machine F` generic binders remain. Anonymous bodies and capture syntax remain a separate proposal.

<a id="named-structural-callable-types"></a>

## Callable types and construction

Write an authored structural callable signature as the entire right-hand side
of a [transparent data alias](generics.md#transparent-type-aliases). Use the
alias name wherever the signature is needed, including parameters, results,
fields, locals, container elements and generic arguments. A signature nested
inside another signature also uses an alias. The alias names a type. Supplying
a named machine selects the code.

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
let current: u64 = operations.value(@counter);
```

The alias's semicolon closes its complete signature and contract. Its parameter
names bind the callable's formal arguments and `result` denotes the callable's
result. A machine returning the alias writes its own clauses after the alias
name.

```omega
data ByteReader = machine(offset: u32) -> u8
    requires offset < 256
    reaches none;

machine open_reader(ready: bool, reader: ByteReader) -> ByteReader
requires ready
{
    reader
}
```

A caller establishes `ready` when calling `open_reader` and establishes
`offset < 256` when invoking the returned reader. Lifetime binders and ordinary
`requires`, `ensures`, reach, invocation, suspension, blocking, crash, progress,
resource and custody contracts retain their meanings. A runtime callable has a
fixed finite service ceiling that its type must state. `reaches none` means
empty, and a callable type that omits `reaches` is an
[open callable contract](effects.md#open-callable-contracts). Declaring an
alias for an open contract is valid. Expand the alias and check the position
where it is used. A static selection may use an open contract. A runtime use
requires a finite reach ceiling, including through another alias
or a container. Omitted `crashes`, `suspends`, `blocks`, and `terminates` take
their uniform safe defaults everywhere (no crash routes, no suspension, no
blocking, and guaranteed termination).

For example, `data Predicate<T> = machine(value: T) -> bool;` names an open
contract. `const Accept: Predicate<u8>` admits a statically selected machine
and retains its effects when called. A runtime parameter `accept: Predicate<u8>`
rejects because the contract leaves its reach ceiling open. Naming the signature
preserves its structural identity and all its obligations.

In a callable-valued context, a named machine reference selects an exact closed
declaration application. A qualified named implementation member is eligible;
the conformance must be explicitly named, and the exact overload and all static
arguments resolved by ordinary selection. No search for a unique visible
implementation or implicit whole-trait conversion is introduced. A runtime callable
requires closed type, machine and evidence arguments at construction. Existing explicitly finite
value families retain their declared coverage, as described in
[Terminal dispatch](../terminal-psi/dynamic_dispatch.md#finite-generic-method-families).

Construction proves ordinary [contract refinement](machines.md#substitution):
the selected body must accept every input permitted by the callable requirement,
provide its guarantees, and stay within its operational/resource/custody bounds.
Substitute any static callback or conformance-member reach dependencies before
checking the closed selection against the destination callable's finite ceiling.
It does not run the body. Machine values contain code selection and retained
contract evidence, not an implicit state capture, receiver, allocation, raw
address or new source of authority. Ordinary initialization must establish a
callable; no null/default callable or unchecked integer-to-callable cast exists.

## Invocation, storage and evidence

Calling `f(args)` or `record.operation(args)` uses the value's current callable
contract and exact argument/result mapping. It proves current preconditions and
access obligations, retains permitted effects and progress, and supplies checked
postconditions and returned-borrow origins. Calls can take zero, one or multiple
state arguments. Parentheses around the callee are optional:
`(record.operation)(args)` invokes the same callable. The record supplies the
field and contributes no implicit receiver argument.

Additional body-derived semantic facts follow the
[local-summary boundary](state_contracts.md#local-call-summaries). A retained
exact checked selection may use its summary in the same fixed verification
unit; an unknown callable or abstract requirement uses its contract. Target
prediction and mere availability of an implementation do not establish an exact
selection. Callable construction and conversion check any inferred private
entry conditions as part of the effective input contract; a helper needing a
positive argument cannot inhabit a callable that admits zero. The originating
interface must never be silently narrowed from a selected body's requirements.

A member extracted from the record returned by [`Provider::get`](../build/component_publication.md#owned-runtime-providers)
also carries the borrow of the installed owner. A code-only shape cannot erase
the lifetime of the backing code. Forwarding that member through a helper or
storing it for later use retains the loan until its last use.

Forwarding, reassignment, joins, fields and containers preserve the selected code
and its contract evidence. Known selection may narrow the operational envelope
only by [retained checked evidence](effects.md#known-dynamic-selections).
Unknown selections use the declared ceiling. Possible demands union at joins;
guarantees intersect. A reusable body cannot adopt one caller's stronger facts
or an optimizer's target prediction as an unconditional promise.

<a id="bundle-evidence-field-type"></a>

For a field `step: NonzeroIsPositive`, `laws.step(n)` invokes the selected
machine. In a proof argument, `use_step::<laws.step>(n)` cites its checked
evidence for the complete aliased implication. Storing the field requires
ordinary callable refinement. At citation, establish the premises for the
actual argument and check the evidence for every selection still possible
there. A citation executes no callback. A guarantee conditional on normal
return or a storage change retains that condition. Reassigning a field
replaces its selection and the evidence available from it.
[Logical hypotheses](../proofs/mathematical_bindings.md#logical-hypotheses-and-machine-use)

A code-only value is copyable where its complete qualifications and custody
allow. Copying it does not borrow or extend the lifetime of any state argument.
Code lifetime and replacement dependencies still apply. A record containing
mutable state references is governed by those references' ordinary multiplicity,
not by the copyability of its callable fields.

Operations records are ordinary records. Their fields are checked independently;
mixing compatible machines from different named implementations is permitted
unless a published record predicate or explicit evidence relates them. Field
completeness is not a proof of cross-operation laws, matching allocators, or a
shared implementation identity. Such relationships must be stated and proved.
Static trait guarantees do not appear on a record that does not carry them.
A trait's [schema](conformances.md#implementations-are-operation-records) has
requirement-bound callable fields for its machine requirements, ordinary values
for its explicitly typed fields (including structural callables and evidence),
and validity obligations for its constraints.
Construction checks each according to its declared type. No resultless machine
member is silently converted into proof-irrelevant evidence.

Forwarding a requirement-bound selection into a structural callable field
preserves its original invocation route; it does not acquire a requirement
identity from the destination record or field name. This is ordinary value
construction, not `satisfies` rebinding or a new executable wrapper. Runtime
selection alone needs no additional state record: explicit state arguments are
needed only when the operation itself requires state.

[Same-family record transport](../proofs/contracts.md#exact-matching-and-evidence-transport)
may also admit a requirement-bound callable at a provably equal application of
the same requirement. It keeps its machine and stays bound to that requirement;
dependent evidence concerns that actual selection. Runtime descriptors are
reused only with compatible representation and calling shape; this is not a
wrapper-generating conversion.

Callable addresses do not automatically supply executable equality, ordering,
hashing, or proof identity. Ordinary conformance synthesis needs its published
derivation; it cannot compare descriptors or hidden witness tags as a shortcut.

In proposition contexts, a call must independently satisfy the ordinary proof
admission rules. A stored callable's signature or absence of effects does not
establish totality, termination, mathematical identity or a rewrite law.

## Static callable selections

Decision `operation-record-implementations` (2026-11-09) adds a static value
form beside the runtime one. A static callable selection is an exact machine
declaration with its supplied static arguments, its complete contract, any
remaining generic parameters, and any binding to a named requirement. It may be
a field of an ordinary static record, a static argument, or the result of
compile-time evaluation. It is a canonical static atom whose identity is the
declaration and static application, never an address, generated code, a body
comparison or behavioral equivalence. It has no runtime representation: a
consumer taking the record as a static parameter calls the selected declaration
under its exact published contract, with reach, suspension, blocking, crash,
termination and result relations projected per selected field.

The same record schema may be materialized at runtime, where each callable field
is the descriptor described above and ordinary fields retain their ordinary
representation. Erased fields contribute no runtime storage. Materialization
requires every selection's static arguments closed and a finite published
envelope; an open generic family has no descriptor.
[Implementations](conformances.md#implementations-are-operation-records)
are records of these selections and their explicitly declared ordinary fields.

## Static and runtime selection

A `const` parameter of callable type selects a declaration statically under
[typed static parameters](generics.md#typed-static-parameters). It remains
eligible for specialization and direct calls and is not a runtime parameter.
The same closed callable type may instead type an ordinary runtime parameter.
A runtime callable does not become a static generic argument merely because
the optimizer predicts its target. Explicit generic instantiations can produce callable values
once their static arguments close. Their callable contracts use the checked
application's substituted [operational dependencies](effects.md#static-callback-operational-dependencies);
construction still proves refinement against the destination callable type.

Machine values can share consumer code across runtime choices. Generics can
specialize that consumer, and a program can combine both. Neither spelling
promises inlining, exact body counts or a specific indirect-call cost.

## Representation and component boundaries

The baseline is an indirect callable descriptor with a fixed contract and
calling shape. It has no semantic global roster of every assigned machine.
Adding an admissible target does not change the callable type or every holder's
layout. Native descriptor encoding is target-owned; it is not promised to be a
raw pointer, a particular word count, or immune to indirect-call mitigations.

Closed-world reachability, resource checking and devirtualization still apply.
An optimizer may prove a target set and use direct calls or finite dispatch, but
that set is optimization evidence, not part of source type identity. Retain the
same contract, argument correspondence, costs and code dependencies.

Local callable descriptors use within-artifact calling conventions. They do not
cross an independently replaceable component boundary as unchecked pointers.
Use boundary requirements with their `CallPlan`/`StatePlan`, and a local proxy
machine when a local callable interface is wanted. Code retention, outstanding
borrows and era custody follow [component publication](../build/component_publication.md).
An indirect representation removes roster-layout coupling; it does not make old
code or state safe to unload while values still depend on it.
