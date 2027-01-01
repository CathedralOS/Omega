# Machines and contract refinement

An executable machine is a contracted transition system with declaration identity. Given
inputs, state, and authority, it produces an observable trace and may reach a
terminal outcome. Productive machines may run forever; a function returning a
value is a special case, not the definition.

Every machine is a named declaration. Static callbacks select those declarations
and pass explicit context data; Omega has no anonymous machine expressions or
implicit capture environments. [Runtime machine values](machine_values.md) store
a selected named machine under a complete callable contract, and
[some packages](some_packages.md) pair explicit state with callable fields
without anonymous syntax.

## Static declarations and explicit state

Machines are static declarations independent of data. Named implementations
satisfy traits, while data types appear only as ordinary signature types or
trait arguments. Omega has no conformance data subject or `Self` type binding
([conformances](conformances.md#data-and-code-are-independent)), and no `self`
parameter, implicit receiver, bound-method value, or receiver-inserting call
syntax. Predicate-only `self` inside data/default-domain and named-domain
predicates ([domains](domains.md#declaration-and-membership)) is not a machine
parameter and does not alter this rule.

Data declarations never own machines or serve as machine namespaces; a
carrier-attached declaration such as `machine Counter::increment` is rejected
even with an explicit parameter. Import the declaring file to call its
machines—for example, `use counter.omg;` makes the free machine
`|counter|::increment` selectable. Use `::` in a declaration path only for a
trait requirement, named implementation member, domain operator, or lexically
visible nested declaration. Package visibility and declaration identity stay
independent of argument types.

```omega
data Counter { value: u64; }

machine clear(counter: @mutable Counter) {
    counter.value = 0;
}

machine example() {
    mutable counter: Counter;
    clear(@mutable counter);
}
```

Every argument—including context and capabilities—is explicit. For example,
`Build::dependency(plan, |dependency|::from_source(source))` passes the Build
plan as its first argument, and `use {omega}/build/dependency.omg;` imports the
helper that builds the dependency description. Owned, shared, mutable, and
write-only access keep their normal ownership, invariant, effect, and proof
contracts. Trait requirements and satisfiers match parameters
position-for-position: a satisfier never declares a parameter its requirement
lacks. A boundary provider consists solely of its satisfier machines, with no
provider value or hidden state; state that outlives a call is returned as a
value and passed back by the caller. Nested machines likewise take explicit
arguments on every call.

Keep invocation scratch in local bindings or local data instances. Pass values
another machine needs as arguments, and store data in a record only when that
record genuinely owns the state or resource lifetime. This adds no
machine-scoped scratch storage, implicit capture, or new local lifetime rule;
implementations must support ordinary local storage and borrows rather than
forcing temporary buffers into persistent context records. Entry state uses
normal stack or static storage unless an explicitly installed entry contract
supplies arguments (as with UEFI handoff); declaring a mutable context parameter
triggers no automatic allocation. See
[entry arguments and storage](../build/entry_roots.md#entry-shape-and-arrival-bridge).

The compiler rejects `self` parameters, receiver expressions, and
carrier-qualified machine declarations.

## Declaration forms

At package or module scope the form of a declaration tells callers what they
can use in a proof.

| Form | Meaning |
| --- | --- |
| `machine name(...) -> Result = expression;` | A checked, transparent equation. Callers can unfold it. Executable uses require a realization. |
| `machine name(...) { ... }` | A checked implementation with an optional result type. Callers reason from its contract. A theorem with an empty body still has to prove its guarantees. |
| `boundary machine name(...);` | A standalone assumption with a result, a claimed contract, or both. Use requires admission. It supplies no execution. |

```omega
machine square(value: u8) -> u16 =
    (value as u16) * (value as u16);

machine calculate(value: u8) -> u16
ensures result <= 65025
{
    square(value)
}
```

A proof can reduce `square(3)` to `9`. A caller of `calculate(3)` gets the
written bound. Publishing `ensures result == square(value)` would also give
that caller the equality. Purity, visibility, termination and the shape of a
braced body never imply transparency. Changing between these forms changes
the published proof interface.

[Equations](../proofs/mathematical_bindings.md#named-mathematical-definitions)
always have a result type and are pure and total on their declared domain.
The [realization rules](../proofs/mathematical_bindings.md#executable-realization)
let one equation serve both proofs and execution. Mathematical assumptions
use the [standalone boundary form](../proofs/mathematical_bindings.md#assumptions-and-executable-demand).
Trait requirements and authorized toolchain declarations have separate
[supply rules](#supply).

Header clauses end at the next clause or body. A semicolon terminates an
equation, a bodyless declaration or a requirement. See
[machine header delimiters](state_contracts.md#machine-header-delimiters).

Placing a fixed operator token after `machine` (such as `machine + add(...)`)
binds expression syntax to that named machine rather than creating a second
executable kind or contract system.
[Operator declarations](expressions.md#operator-declarations) governs token
selection and family ownership; the supply rules below govern bodies and
realizations.

Runtime calls, [semantic evaluation](evaluation.md),
[proof citation](../proofs/contracts.md), task activation, trait satisfaction,
and boundary import/export all consume the same machine construct. Eligibility
depends on a machine's complete contract and call context—not separate `async`,
`proof`, or `const` machine kinds. Compile-time evaluation may erase runtime
execution without changing meaning. Logical conditions, mathematical
abstractions, and compiler-owned proof term formers are not extra executable
supply modes.

## Call preconditions

Every machine call—named or token-bound, runtime, compile-time, or
mathematical—must prove the selected contract's `requires` under exact argument
substitution. A mathematical application must prove those premises before
forming its result term, not only when using `ensures`. Erasing or discarding
the result never waives preconditions, and a total body behind a narrower
contract never widens that contract to accept all inputs.

The body proves its result's validity and guarantees assuming its declared
premises; the caller proves those premises from assumptions, guards, and checked
evidence. This obligation is not restricted to conditions the automatic prover
can decide: missing evidence rejects the call, though failed proof search never
proves falsity.

Recursive proof applications must both prove the callee's substituted premises
and satisfy the well-founded descent obligation; neither substitutes for the
other. See [citation and induction](../proofs/contracts.md#citation-and-induction).

## Supply

Executable boundary operations are requirements inside boundary traits; use a one-member
trait when independent selection is needed without making data own code.

| Supply | Source and obligation |
| --- | --- |
| Checked equation | A transparent `= expression;` definition with checked mathematical meaning and executable realization where demanded and valid. |
| Checked body | An ordinary machine with a checked `{ ... }` body, including generated/default bodies after generation. |
| Required body | A bodyless trait/component machine requirement; a boundary operation belongs to a boundary trait, including a one-member trait when independent selection is required. |
| Native provider | A package-local `Build::bind_native::<Requirement>(builder, target, locator)` row backing an exact boundary requirement under its pinned contract, calling policy, and foreign admission, with no forwarding declaration. |
| Admission-bearing declaration | A standalone bodyless `boundary machine` publishing an assumed term or an unproved claim for separate owner acceptance, even when its result has an executable type. |
| Compiler-supplied primitive | A bodyless exact toolchain declaration with an authorized closed-catalog implementation and fixed semantic contract; not selectable by naming or user registration. |

All required-body forms share one supply meaning. Checked artifacts record
required, checked, compiler-supplied, externally supplied, and admission-bearing
supply explicitly—a single `boundary` Boolean cannot represent those
distinctions. A bodyless free machine outside the authorized compiler
catalog requires `boundary` and an assumed result or claim. Compiler-catalog
supply is automatic. A standalone assumption can never acquire a provider
through Build. A braced boundary implementation still follows the checked
body and boundary rules. An equation cannot be declared `boundary`.

Token-bearing machines obey the same supply rules: direct declarations own
checked bodies, and trait requirements use named implementations. Carrier and
authority values remain explicit parameters. `satisfies` never attaches a body
to an otherwise bodyless direct declaration.

`boundary` marks a crossing, not its direction: imports and exports are relative
to an artifact, and requirements plus composition decide provision versus
demand. `satisfies` names an exact trait requirement and inherits its contract
for a checked implementation. An irreducible native implementation is supplied
by a package-local Build binding mapping that requirement and target to a typed
locator, with no per-symbol forwarding declaration; helpers that compute binding
data are ordinary checked code. Literal locator lengths are inferred rather than
manually counted in a return type or Build generic argument. A native binding
chooses backing, not source conformance evidence or execution authority.
Compiler intrinsics come from the sealed declaration/signature/target catalog
with no binding payload. See [foreign bindings](../build/foreign_bindings.md)
and [provider selection](../build/provider_selection.md).

Composite providers use ordinary checked bodies; only irreducible foreign leaves
use Build-owned native supply. The toolchain derives their conformance closure,
coverage, dependencies, reach, and admission inputs. Programs cannot hand-craft
provider-plan rows or reauthor inherited ceilings in a binding.

### Generic sealed primitives

Compiler-supplied primitives may bind types, const parameters, and lifetimes,
including the generic and borrowed-result families needed by
[core indexing](expressions.md#contract-gated-core-operations). The compiler
identifies an authorized primitive by sealed source/package custody, normalized
generic signature, and complete contract. Renaming binders creates no new
identity; binder kinds, bounds, lifetime relations, domains, access, operational
clauses, and result obligations are all part of the admitted schema, so matching
a name or parameter count is never enough.

Each use substitutes exact arguments into the admitted schema under ordinary
generic-machine rules, and the compiler supplies only the operation authorized
for that instantiation and target. A user declaration that copies a spelling or
signature, or alters a contract outside authorized source, receives no primitive
supply. Closed-catalog admission is neither user registration nor Build provider
selection.

A token-bearing primitive may directly own an operator such as `[]` or `[..]`.
The checker verifies its full contract at every use before intrinsic
realization, with no mandatory forwarding wrapper and no reliance on inlining to
avoid overhead.

### Target-scoped families

Target names are Build and toolchain data, not declaration modifiers or
contextual keywords; target-prefixed machine declarations and implicit
same-path target-body families are rejected.

OS-specific or architecture-specific implementations are ordinary named
implementations of a trait requirement. Build maps each target to its exact
implementation through [provider selection](../build/provider_selection.md).
Even when several targets share one implementation, selection stores explicit
target-keyed rows; source declarations never carry target tags or alternate-body
identities.

Psi resolves, types, checks, and publishes every supplied implementation once,
independently of the realization target set. Omega then picks the Build row for
each realized target and checks the selected closure's ABI, imports, layout, and
ISA compatibility. Missing or incompatible supply rejects that realization;
selection never hides an unchecked body or grants authority. See
[multi-target compilation](../build/configuration.md#multi-target-compilation).

## Substitution

A machine's public contract covers input/state/result relations, failure/crash
and cancellation, service reach and authority, progress and operational
ceilings, atomicity/reentrancy, context-visible resources, and observable
calling or representation plans. A provider refines a requirement when every
provider trace (under the permitted observation projection) is allowed by the
requirement and demands no more from its caller:

| Axis | Substitution condition |
| --- | --- |
| Preconditions | Requirement premises imply provider premises. |
| Result/state guarantees | Provider guarantees imply requirement guarantees. |
| Service reach | Provider row is a subset of the requirement ceiling. |
| Suspension/blocking | Each possibility is permitted independently by the corresponding ceiling. |
| Failure, crash, cancellation | Visible outcomes are a subset of permitted outcomes. |
| Termination/progress | Every positive guarantee is preserved under no stronger premises. |
| Context-visible resources | Demand fits the promised ceiling. |
| Atomicity, reentrancy, calling plan | Behavior is compatible with or stronger than the pinned promise. |

For a generic application, substitute its published
[static binder contract dependencies](effects.md#static-binder-contract-dependencies)
before checking suspension/blocking, crash, and termination refinement. The
generic body must meet its declared ceiling for every admitted callback. Never
narrow a fixed opaque ceiling by inspecting a private implementation.

Admission conjoins every axis independently: matching signatures or passing one
analysis is never enough. A stronger implementation does not take on the
requirement's identity. Remote execution, handoff, or scheduling that alters any
observable item requires a different contract.

Internal steps may stutter only within the declared observation projection and
the caller's observation floor. Worker blocking cannot become invisible to evade
a no-block context, nor can authority use, resource cost, failure, cancellation,
or required temporal behavior. Call-site acknowledgements follow
[operational ceilings](effects.md#call-site-acknowledgements) without changing
machine identity or invocation mode.

## Nested machines and identity

An ordinary machine may declare a nested [`asm machine`](assembly.md)
wherever it may declare a nested machine. An assembly body uses its own
local block declarations for control flow.

Named machines may nest to any depth, and Omega has a single machine declaration
kind. Nesting only restricts name visibility; it allocates no data, captures no
runtime bindings, retains no enclosing activation, and imposes no stack layout.
Every nested machine has its own signature, contract, and identity.

A machine body consists of its executable statements followed by zero or more
nested machine declarations. The executable portion ends with a transition, a
result expression, or an allowed Unit completion. Use a final `transition`
for branching completion; a `match` is local and must rejoin, not take the
place of a terminal expression. See [local work and terminal dispatch](patterns.md#local-work-and-terminal-dispatch).
Trailing nested declarations do not require a transition. Once they start,
executable statements cannot resume. This layout rule applies recursively. Nested machines
are visible throughout their enclosing body (including before their textual
position) and inside its nested scopes. Duplicates obey ordinary name and
overload rules; nesting adds no new overloading rule.

Name resolution is strictly lexical. Outside its enclosing machine, a nested
helper is inaccessible and qualification cannot reach it. Siblings can call
each other but cannot reach into a sibling's private descendants. Calling a
visible ancestor recursively enters its entry point, not a saved activation or
an interior point of its body. Nested machines cannot be exported; exporting an
enclosing machine never exports its helpers.

Each nested machine has its own runtime parameters and locals. Enclosing runtime
bindings are out of scope, so a helper may reuse their names or see a package
constant with the same name. Pass any runtime value a helper needs—including
references, capabilities, and lifetime-bearing values—explicitly. Enclosing
generic value binders stay in scope and reserve their names under the
[local binding rule](state_contracts.md#bindings-and-arrivals).

Enclosing static generic bindings stay in lexical scope, with resolution and
specialization tracking their exact identities and creating no implicit runtime
environment. Nested contracts may reference that static context and their own
parameters, never another invocation's locals or live facts by lexical ancestry.
Every nested helper is checked against its own written contract under
[explicit call contracts](state_contracts.md#explicit-call-contracts): callers
prove its written `requires` and import only its written `ensures` and
`crashes` / `crashes?` clauses through argument substitution, never implicit
runtime capture or body-derived summaries.

An ordinary call resumes its continuation on normal return. A call in a terminal
`transition` arm forwards its normal result directly as the current invocation's
result, with no continuation left in that invocation. A nested machine's return
completes only its own invocation, never an arbitrary lexical ancestor. Both
forms obey the same contracts, call acknowledgements, and explicit arguments;
only call position matters, never nesting depth.
[Invocation contracts](state_contracts.md#terminal-calls-in-transition-arms)
governs argument, result, cleanup, and fact obligations.

Resolution verifies visibility and records declaration context before flattening
lexical nesting into flat machine identities and explicit calls or transfers.
Source ancestry survives for identity, diagnostics, and debug info, not as a
runtime parent stack. Lowered IR may use basic blocks and jumps while source
code uses only named machines.

Calling a machine does not mandate a physical call frame. Inlining, tail
transfer, frame reuse, and fusion must preserve observable contracts, loans,
cleanup, and composed storage bounds. Runtime recursive cycles must meet the
constant-stack rule in
[termination](termination.md#calls-and-productive-loops); stack-growing
recursion is not permitted.

## Published identity

A machine's normalized semantic contract is independent of source syntax and
lowering. Its published identity combines its substitutable contract, supply
mode, and observable boundary calling plan. Component manifests, proof
artifacts, admission, and replacement checks preserve that identity even after
runtime lowering erases proof-only material. The compiler-derived reach
dependency is part of this contract under
[automatic reach propagation](effects.md#static-callback-reach-dependencies).
Neither an implementation body hash, a source keyword, nor opportunistic
narrowing of an opaque requirement can replace published identity. Private
ranking witnesses follow the separate
[identity rule](termination.md#published-guarantees-and-private-witnesses).

`05_machine_contracts.json` exposes this split as sibling `contract` and
`implementation` objects: `contract` reports supply, normalized service and
operational ceilings, published termination, and contract identity;
`implementation` reports the checked summary and private witness. Binding and
component tools pin `contract` rather than folding proof-local implementation
fields into it.
