# Mathematical bindings and logical hypotheses

## Scope

This page specifies the source forms for the [mathematical foundation](foundation.md).
Braced machines establish contracts. Transparent machine equations
name mathematical terms and predicates, and ordinary constrained records,
domains, theorem parameters, and squash carry witnesses and existence evidence.
Omega has no `forall`, `exists`, `claim`, `proposition`, or `implies` keywords,
no dedicated formula declarations, and no executable proposition results.
Transparent `proposition name(...) = formula;`, formula-less `proposition`
declarations, and `proposition ... evidence ...` declarations with named evidence
outputs are retired and rejected by the parser;
assembly effects such as `|assembly_model|::port_written` are compiler-known
declarations of the core library supplied only on import of the authenticated assembly model.

Psi elaborates these forms into the common calculus, with independently checked
terms, contracts, and assumption closure.

## Importing the mathematical foundation

The toolchain file `{omega}/language/core/proof/foundation.omg` exports the
mathematical foundation formers (`Level`, `Type`, `Strict`, `Empty`, `Squash`,
`Box`, and `Identity`) and their sealed mathematical operations (`reflexivity`,
`eliminate_identity`, `maximum_level`, `absurd`, `box`, `unbox`, `open_box`,
`squash`, and `open_squash`). Examples below use
this file-local import:

```omega
use {omega}/language/core/proof/foundation.omg as proof;
```

Ordinary [file lookup](../language/modules.md#names-and-imports) resolves the
alias and member. The proof kernel recognizes those exact declarations from that
toolchain file and applies their formation, introduction, and elimination rules,
regardless of the local alias name. Same-named declarations in local code or
other packages keep their ordinary meaning, and these names remain normal
identifiers. Only an explicit import exposes these core declarations to another
file. None of these foundation declarations has a runtime representation, and
none may be invoked as an executable machine or materialized into runtime bits.

The sealed core declaration `|proof|::Identity::<Carrier>(left, right)` exposes
proof-relevant identity, checked by the `Id` formation rules for its type,
universe, and subjects. It neither returns an executable Boolean, assumes its
own proof, nor introduces a runtime proof operation. Value `==`
keeps ordinary operator selection in facts; see
[data identity in facts](contracts.md#data-identity-in-facts).

### Constructing and using identity proofs

`|proof|::reflexivity(value)` proves `|proof|::Identity::<T>(value, value)`.
Infer the carrier from the value or its expected identity type. The explicit
form `|proof|::reflexivity::<T>(value)` checks the argument against `T`, including
when a nested call such as `|proof|::absurd(contradiction)` needs that type.
Reject ambiguous carriers and conflicting type information.

Given `equality: |proof|::Identity::<T>(start, end)`, the call
`|proof|::eliminate_identity(equality, motive, base)` has type
`motive(end, equality)`. The motive takes a target in `T` and evidence of
identity from `start` to that target. Its result is in `Type<v>` or `Strict<v>`
at an independently checked level. Check `base` against
`motive(start, |proof|::reflexivity(start))`. At reflexivity the call computes
to `base`. For a strict result, box the family and base, apply the
[identity eliminator](inductive_profile.md#primitive-rules), then unbox.
This rule preserves proof relevance and gives no general uniqueness of
identity proofs.

```omega
machine reverse_goal<u: |proof|::Level, T: |proof|::Type<u>>(
    start: T, target: T, evidence: |proof|::Identity::<T>(start, target)
) -> |proof|::Type<u> = |proof|::Identity::<T>(target, start);

machine symmetry<u: |proof|::Level, T: |proof|::Type<u>>(
    start: T, end: T, equality: |proof|::Identity::<T>(start, end)
) -> |proof|::Identity::<T>(end, start) =
    |proof|::eliminate_identity(
        equality, reverse_goal::<u, T>(start), |proof|::reflexivity(start)
    );
```

Symmetry, transitivity, transport and congruence are ordinary mathematical
definitions. [Quotient evidence](quotients.md#quotient-evidence-in-source)
uses the same identity types and transport.

### Strict logic

The strict-layer foundation formers and operations map directly to the
[kernel rules](kernel_metatheory.md) without adding special `match` rules,
keywords, or anonymous mathematical functions:

- **`|proof|::Empty` and `|proof|::absurd`:** `|proof|::Empty` is the
  uninhabited strict proposition in `|proof|::Strict<0>` and has no constructor.
  Ordinary fieldless records (`data Tag {}`) are inhabited records, never
  mathematical falsehood. `|proof|::absurd(contradiction)` (or explicitly
  `|proof|::absurd::<Goal>(contradiction)`) eliminates
  `contradiction: |proof|::Empty` into any mathematical target `Goal` of sort
  `|proof|::Type<level>` or `|proof|::Strict<level>` via `EmptyEliminate`.
  Omitting the explicit target requires an expected mathematical type from the
  enclosing context; ambiguous or unconstrained uses reject.
- **`|proof|::Box`, `|proof|::box`, `|proof|::unbox`, and `|proof|::open_box`:**
  For `Claim: |proof|::Strict<level>`, `|proof|::Box<Claim>` forms a type in
  `|proof|::Type<level>`. `|proof|::box(evidence)` (or
  `|proof|::box::<Claim>(evidence)`) wraps `evidence: Claim` into
  `|proof|::Box<Claim>` (`BoxIntro`), inferring `Claim` from `evidence` or the
  expected type when omitted. `|proof|::unbox(boxed)` recovers `Claim` from
  `boxed: |proof|::Box<Claim>` (`BoxEliminate` with a constant motive).
  `|proof|::open_box(boxed, motive, prove)` performs full dependent elimination
  of `boxed: |proof|::Box<Claim>` along a motive
  `|proof|::Box<Claim> -> |proof|::Type<target_level>` or
  `|proof|::Box<Claim> -> |proof|::Strict<target_level>`, given
  `prove: (evidence: Claim) -> motive(|proof|::box(evidence))`, producing
  `motive(boxed)` (`BoxEliminate`). When `Claim` is `|proof|::Squash<Witness>`,
  opening the box yields `|proof|::Squash<Witness>`, which still obeys ordinary
  squash elimination. See also [set quotients](quotients.md#set-quotient-foundation).
- **`|proof|::Squash`, `|proof|::squash`, and `|proof|::open_squash`:**
  For `Carrier: |proof|::Type<level>`, `|proof|::Squash<Carrier>` forms a strict
  proposition in `|proof|::Strict<level>`. `|proof|::squash(witness)` (or
  `|proof|::squash::<Carrier>(witness)`) establishes existence from
  `witness: Carrier` (`SquashIntro`), inferring `Carrier` from `witness` or the
  expected type when omitted. `|proof|::open_squash(present, prove)` (or
  `|proof|::open_squash::<Carrier, Goal>(present, prove)`) eliminates
  `present: |proof|::Squash<Carrier>` into a strict target
  `Goal: |proof|::Strict<target_level>` using a named mathematical function or
  partial application `prove: Carrier -> Goal` (`SquashEliminate`). Attempting
  to eliminate a `Squash` into a relevant `|proof|::Type<target_level>` target
  (extracting the witness) is rejected by the kernel.

## Universes and mathematical function types

Compiler-known core names expose the universe hierarchy without reserving sort
keywords:

```text
domain_level: |proof|::Level                         universe-level binder
Domain: |proof|::Type<domain_level>                  mathematical type
Predicate: Domain -> |proof|::Strict<target_level>   predicate
Family: Domain -> |proof|::Type<target_level>        dependent family of types
function: (value: Domain) -> Family(value)           dependent mathematical function
```

`|proof|::Level` is the checked universe-binder kind—not a runtime integer
carrier or a type of ordinary values. Generic telescopes accept it, and level
expressions follow the calculus's level grammar and constraints. A level binder
may reuse a builtin type name such as `u`, which resolves as a level under the
[builtin naming rules](../language/modules.md#builtin-type-names).
`|proof|::Type` and `|proof|::Strict` resolve to fixed compiler-known
declarations, not structs, import-sensitive conventions, or binding modifiers;
display aliases cannot alter their identity. Sort formation, equality, and
elimination follow the foundation, separate from `[erased]`, multiplicity, and
runtime representation.

`|proof|::maximum_level(first, second)` is a level expression wherever a
level is accepted, including in `|proof|::Type<|proof|::maximum_level(u, v)>`.
Both operands must be levels. It denotes their least upper bound under the
kernel's level ordering, including after substitution for independent level
parameters. It creates no runtime integer and cannot lower a universe.

In the notation above, arrows represent dependent Π-types (this notation is not
an inline function-type spelling for an Omega generic argument). `Domain -> Codomain`
abbreviates a non-dependent Π. Arrows associate to the right, and a named domain
binder scopes over its codomain, never over earlier parameters. A type family
`Domain -> |proof|::Type<target_level>` needs no dependent arrow itself; applying that family in
a function's result type does.

In proofs, a well-formed mathematical function type can instantiate a generic
type parameter at its checked universe level. For a Cauchy sequence's field
`state: State`, a theorem may supply a function from natural numbers to rationals;
projecting `state` recovers that function, and the named sampler can apply it to
an index. Any runtime use still requires a checked realization.

Universe inference may omit routine levels at definitions and calls, but
generalization must deterministically publish the full level telescope and
constraints from the declared interface alone, independent of private body
edits. The body checks against that interface and cannot silently strengthen it.
Where inference or generalization is underdetermined, the compiler requires
explicit annotations. Checked interfaces keep all explicit levels and
constraints even when documentation elides them. No inferred universal sort,
impredicativity, or implicit resizing is allowed.

## Named mathematical definitions

At package or module scope, write `machine name(parameters) -> Result = body;`.
Place optional generic parameters after the name and before the ordinary
parameter list. Each ordinary parameter has an explicit type after `:`.
The required result type follows `->` and may depend on the parameters. Write
`()` for a definition with no ordinary parameters. Use a
[value constant](../language/constants.md#value-constants) to request compile-time
evaluation of a value.

```omega
machine greater_than(limit: i32, value: i32) -> |proof|::Strict<0> =
    value > limit;

machine compose<input_level: |proof|::Level, middle_level: |proof|::Level, output_level: |proof|::Level,
              Input: |proof|::Type<input_level>, Middle: |proof|::Type<middle_level>, Output: |proof|::Type<output_level>>(
    outer: Middle -> Output, inner: Input -> Middle, value: Input
) -> Output = outer(inner(value));
```

Mathematical functions, predicates and type-valued definitions all use this
form. The compiler checks the body under its declared parameters and records
a transparent term. Dependencies come from those parameters or explicitly
resolved declarations. A definition cannot capture machine locals. Naming a
proposition neither proves it nor requests evaluation.

`let` binds locals only. Local parameterized definitions and anonymous
mathematical functions are unavailable.

The compiler must check every mathematical definition in the
[validation subject and its required dependency closure](../build/validation_subjects.md#closure),
including private, unused and unexported definitions in the subject. If the
compiler cannot establish the mathematical meaning of a reference in a
definition, it must reject the definition with a diagnostic. The same rule
applies when the failure occurs in a transitive dependency.

Build can [select a public definition](../build/scoped_execution.md#selecting-product-declarations-without-executing-them)
for [independent checking from saved Psi](../terminal-psi/product.md#named-mathematical-exports).
Selection controls publication. It preserves the checked statement, premises,
body, guarantees and assumption dependencies without creating runtime demand.
Omitting a definition from the export list never exempts it from required source checks.

### Purity and contracts

An equation must denote one stable result for every input satisfying its
parameter types, domains and `requires`. Check the expression under exactly
those premises. Prove any `ensures` against the result independently of callers.
Direct applications can use both the checked guarantees and the equation.
Recursive calls require checked well-founded descent under the ordinary
[termination rules](../language/termination.md), including `terminates by`.

Reach is empty. An explicit `reaches none` is redundant and permitted.
Reject mutable parameters (`@mutable`), nonempty reach, operational clauses
for suspension, blocking, crashes or callback effects, and `terminates?`.
The same purity and totality obligations apply transitively, including through
operators and selected implementations. Generic checking must establish them
from the declared requirements. Reject mutation, consumption or creation of
operational authority, unstable or external observations, traps and divergence.
A read of a shared input requires a valid loan and a stable mathematical
subject tied to the exact storage version. Unfolding cannot extend a loan or
restore a fact invalidated by a write.

```omega
machine get(bytes: @[u8], index: u64) -> u8
requires index < bytes.length
= bytes[index];
```

`get(bytes, index)` requires the bound even when its result is discarded,
erased or used only in another proof. A declaration with `requires` permits
only full mathematical application. Reject both `get` as a mathematical
function value and `get(bytes)`. Check every premise after substituting the
actual arguments, before forming or reducing the result. Aliases, conversion
and publication must preserve these obligations. To abstract over a constrained
input, put its domain or proof in an explicit binder. Selecting the whole
declaration against a compatible executable contract is a separate operation.

### Mathematical application

Equations without `requires` elaborate into nested dependent functions over their ordered
parameters. Generic arguments resolve first under their own binder rules, then
ordinary arguments apply left to right by prefix:

```text
machine combine(first: First, second: Second(first)) -> Result(first, second) = ...

combine                            : (first: First) -> (second: Second(first)) -> Result(first, second)
combine(first_value)               : (second: Second(first_value)) -> Result(first_value, second)
combine(first_value, second_value) : Result(first_value, second_value)
```

Passing fewer ordinary arguments yields the remaining function term; the
compiler never infers missing ordinary arguments from context. Passing extra
arguments rejects unless the preceding result is itself a function. When
lowering ordinary arguments of a mathematical call whose callee's inferred type
weak-head normalizes to a dependent arrow, the compiler propagates each
parameter's domain (after substituting earlier lowered arguments) as the
expected type for that argument, unfolding transparent mathematical aliases when
checking constructors and foundation operations. Expected-type propagation lets
expressions such as `consume(|proof|::absurd(contradiction))` inherit their
target type from the enclosing parameter; when no expected type is available or
the callee does not normalize to an arrow, elaboration falls back without
guessing and rejects genuinely ambiguous expressions. Substitution
is capture-avoiding and keyed by binder identity, including across dependent
types and level applications, while keeping retained arguments, exact subjects,
and assumption dependencies intact. Alpha-renaming does not matter, but
capturing a shadowing local is forbidden. Ordinary visibility and qualified-name
resolution apply.

When the kernel refuses an argument of a named mathematical definition with
`ArgumentTypeMismatch`, the diagnostic identifies the failing call, its
one-based argument position and the argument's source span when available.
Report the expected type after applying earlier arguments and the supplied
type using the names in scope at the call. For example, passing a witness
of `P(y)` where `P(x)` is required should show both types. Rendering may
truncate large terms explicitly. Missing source information or an incomplete
rendering preserves the original refusal and its kind. Reporting consumes
no additional proof budget and cannot change acceptance.

When a mathematical definition matches its final parameter `x` of a uniformly
parameterized, unindexed family and the expected type is `R(x)`, the compiler
elaborates the recursor motive by abstracting `x` from `R(x)`. In the branch
for constructor `C` with fields `a`, the expected type specializes to
`R(C(a))`, and a structural recursive call on recursive field `t` has type
`R(t)`. Substitution respects binders and preserves strict-vs-relevant boxing.
A constant motive remains valid when all arms check against the unspecialized
type `R(x)`. An unsupported dependency on a non-final matched parameter is
diagnosed at the match.

These types are mathematical, not successive runtime states:

```text
greater_than        : i32 -> i32 -> |proof|::Strict<0>
greater_than(10)    : i32 -> |proof|::Strict<0>
greater_than(10,20) : |proof|::Strict<0>
```

The final expression is a proposition, not its proof or an executable Boolean. A
partial application is a complete term: it creates no obligation to supply more
arguments, no pending execution, no cleanup debt, and no runtime closure.
Ordinary ownership rules still apply, so mathematical abstraction cannot
duplicate runtime authority.

Mathematical conversion unfolds checked equations on admitted inputs and applies beta and
typed-eta rules. Recursive definitions must elaborate to justified recursion in
the core; arbitrary self-reference is rejected. A kernel lambda is an
elaboration product, not an anonymous source machine.

## Logical hypotheses and machine use

A theorem declares each proof its caller must supply as an explicit generic
parameter, such as `Step: NonzeroIsPositive`. A
[named alias](../language/machine_values.md#named-structural-callable-types)
states the hypothesis's premises and conclusions over its formal parameters, and
the theorem header fixes the proof-argument order:

```omega
data NonzeroIsPositive = machine(value: u8)
    requires value != 0
    ensures value > 0;

machine use_step<Step: NonzeroIsPositive>(count: u8)
requires count != 0
ensures count > 0
{
    Step(count);
}
```

A call such as `use_step::<nonzero_is_positive>(7)` supplies a proof valid for
every `value` admitted by the alias, and the theorem body establishes the premise
for its specific use `Step(count)`. The compiler rejects any inline
`requires machine` hypothesis at a declaration (even if it repeats a header
parameter) and rejects any call that omits a required proof argument.

A proof argument may name a theorem, instantiate another theorem, or project
checked evidence from a bundle. The checker validates it against the full
aliased contract after substituting arguments. If the contract takes its own
proof parameter, that parameter belongs to the contract's header and the outer
caller supplies one proof of the complete contract.

Checked theorem citations supply logical evidence where expected without giving
theorem machines a dummy Type result. This is proof application, not treating a
resultless runtime call as a function. Evidence projected from a bundle keeps
its declared type and subject bindings; the checker never searches visible
declarations to supply evidence implicitly.

The same expected-evidence rule governs ordinary typed field initializers,
including [trait schemas](../language/conformances.md#implementations-are-operation-records).
Citing a checked machine in a mathematical-evidence position supplies evidence
for the declared type rather than a callable selection. For a dependent function
type, the checker introduces every input under its exact binder, establishes the
cited contract's premises, and checks its guarantee against the expected
codomain—so a theorem requiring positive inputs cannot supply unconditional
evidence for all integers. Sibling operation selections substitute verbatim
before checking; matching signatures alone are not enough. This elaboration
works identically outside traits, with no special trait-proof-field conversion
or automatic search; it neither runs the machine nor assumes the unfinished
record's own constraint.

### Pointwise theorem citations

The same rule applies when a theorem requirement's `ensures` unfolds to a
dependent arrow: after the requirement's ordinary parameters, the cited theorem
may accept the arrow's binders as trailing explicit parameters in order, using
its own parameter names. For each arbitrary input at its dependent type, the
checker establishes the cited theorem's premises from available hypotheses and
checks its guarantee against the instantiated codomain. This covers theorem
evidence in conformance rows and congruence evidence for quotient lifts;
ordinary machine calls still pass all their arguments.

For example, if `agree(first, third)` unfolds to `(index: Nat) -> close(first, third, index)`, a row
requiring `agree(first, second)` and `agree(second, third)` and ensuring `agree(first, third)` may cite a
theorem over `first, second, third, index` proving `close(first, third, index)` under those premises. A
theorem that also requires `index > 0` fails because `index = 0` is uncovered.

Evidence identity follows its actual sort under the
[foundation](foundation.md#logical-proofs-and-mathematical-witnesses): strict
evidence drops the cited machine's selection identity, whereas relevant
witnesses never collapse just because they prove the same proposition. Both keep
their derivation and assumption dependencies. Where a callable type is expected
instead, ordinary callable construction and refinement select the machine,
unaffected by erasure or resultlessness.

Checked applications explicitly distinguish logical evidence from executable
declarations. Logical evidence must prove the contract's implication over fixed
mathematical subjects and all admitted parameters: the checker introduces
premises under those exact binders, checks conclusions under them, discharges
the premises on abstraction, and requires their proof under exact substitution
at each application. Nested hypotheses follow the same rule and lexical scope.

A sum input in a logical contract represents one mathematical value of that
sum's checked inductive declaration, not a flattened tuple of case Booleans and
scalar payloads. Uniformly for recursive and non-recursive sums, logical
contracts may test the active case, read payload fields when the case is known,
compare whole sums (including `==` and `|proof|::Identity`), and pass the sum to
mathematical definitions.

Named proof-machine calls and result-bearing mathematical machine applications
obey the same [call-precondition rule](../language/machines.md#call-preconditions):
forming a result without citing its guarantees never bypasses preconditions.
Recursive citations must establish both the substituted premises and the
independent descent obligation.

This mechanism does not generalize executable static callbacks. A logical
hypothesis cannot promise an observed Type result, runtime mutation, ownership
transfer, authority acquisition/consumption, scheduling, or any other executable
action, and a logical Π-term cannot justify operational clauses. Returning
nothing, reaching no services, terminating, and having no failure ceilings do
not make a contract logical—for instance, a resultless reset through `@mutable`
still promises a state change. Live pre/post-state relationships must keep their
operational meaning rather than turning into independent mathematical
parameters.

A fully applied braced machine can occur in mathematics only with a checked
denotation and correspondence under the
[invocation rules](../language/evaluation.md#invocation-admission).
The application remains opaque. Proofs use the published contract, even for
a private, pure, terminating implementation. Omitting ordinary arguments to
such a machine never constructs a mathematical function. Mathematical evidence
never produces a callback entry, effect acknowledgment or resource receipt.

## Witnesses, existence and proof construction

For a strict predicate, an ordinary constrained record gives the source form:

```omega
data Witness<carrier_level: |proof|::Level, predicate_level: |proof|::Level,
             Carrier: |proof|::Type<carrier_level>, Predicate: Carrier -> |proof|::Strict<predicate_level>>
requires
    Predicate(value)
{
    value: Carrier;
}
```

Constructing a `Witness` must establish the full default domain; zero storage is
not evidence of `Predicate(value)`. Its mathematical meaning keeps both the witness and
the checked predicate evidence (bridging strict/relevant sorts where needed),
with no authored proof field required and no permission to drop derivation or
assumption dependencies.

`|proof|::Squash<Witness<carrier_level, predicate_level, Carrier, Predicate>>` expresses witness-hidden existence. Squash
elimination can prove an eligible strict conclusion without extracting an
accessible witness. General dependent pairs remain available: when evidence is
relevant, a bundle stores it explicitly rather than treating it as predicate
gating. Bundle and squash universe levels follow checked formation rules, never
a fixed level-zero shortcut.

Use ordinary dependent records for a mathematical pair with relevant evidence.

```omega
data Evidence<u: |proof|::Level, v: |proof|::Level,
              A: |proof|::Type<u>, B: A -> |proof|::Type<v>> {
    value: A;
    proof: B(value);
}
```

For `item: Evidence<u, v, A, B>`, construction checks the second field at
the actual first value. The projections have types `item.value: A` and
`item.proof: B(item.value)`. Projection from a constructor computes to the
corresponding supplied field. Preserve nominal record identity, dependencies,
levels and relevance when elaborating this dependent pair (Σ). The two
relevant components above require universe `maximum_level(u, v)`. A squashed
pair grants no such projections. No additional pair syntax is required.

This theorem transfers existence from `Premise` to `Conclusion`, passing both predicates
explicitly so the alias contract binds the exact predicates in the theorem
header:

```omega
data Implication<
    carrier_level: |proof|::Level, premise_level: |proof|::Level, conclusion_level: |proof|::Level,
    Carrier: |proof|::Type<carrier_level>, Premise: Carrier -> |proof|::Strict<premise_level>, Conclusion: Carrier -> |proof|::Strict<conclusion_level>
> = machine(value: Carrier)
    requires Premise(value)
    ensures Conclusion(value);

machine existence_follows<
    carrier_level: |proof|::Level, premise_level: |proof|::Level, conclusion_level: |proof|::Level,
    Carrier: |proof|::Type<carrier_level>, Premise: Carrier -> |proof|::Strict<premise_level>, Conclusion: Carrier -> |proof|::Strict<conclusion_level>,
    Step: Implication<carrier_level, premise_level, conclusion_level, Carrier, Premise, Conclusion>
>(
    present: |proof|::Squash<Witness<carrier_level, premise_level, Carrier, Premise>>
)
ensures |proof|::Squash::<Witness<carrier_level, conclusion_level, Carrier, Conclusion>>
{
    // Open present, apply Step to the witness, then squash the resulting Conclusion witness.
}
```

Because the conclusion is strict squashed `Conclusion` existence, the proof eliminates
the input squash into that conclusion, obtains the temporary witness and its
premise, applies `Step`, builds the `Conclusion` witness, and squashes it. The witness
never escapes, and choice is not needed. Explicit constructors, eliminators, and
named proof-machine calls elaborate to checked terms; automation may construct
those terms but never substitute an unchecked success claim.

## Assumptions and executable demand

A standalone bodyless `boundary machine` declares an assumption. An explicit
result introduces an assumed term of that type, even without `ensures`.
Every claimed guarantee needs admission too. A resultless theorem claim uses
the same form with its contract. Check the signature and enforce the same
application and premise rules as for equations on assumed terms. There is
no body to unfold.

```omega
boundary machine choose<carrier_level: |proof|::Level, Carrier: |proof|::Type<carrier_level>>(
    inhabited: |proof|::Squash<Carrier>
) -> Carrier;
```

Each assumption has an exact declaration and trust identity, no provider-search slot, and no
implied algorithm. The receiver must admit it and its transitive dependencies
for the relevant claim role. Conversion, erasure and specialization retain this closure.

```omega
boundary machine unknown() -> u32;
```

Even with admission, `unknown()` has no executable value. Reject an attempt
to run it, take its address, supply it as an executable callback, select it as
an entry or bind it to native code. Executable boundary requirements belong
to boundary traits under the [supply rules](../language/machines.md#supply).

A chosen member of a nonempty subset of `u32` is a valid mathematical subject:
choice yields a relevant mathematical witness, not automatically executable
bits. Source checking, [evaluation](../language/evaluation.md#invocation-admission),
and lowering reject any unjustified runtime demand—including a choice-driven
branch whose arms are constants. Erased proof references make no executable
demand while keeping their trust closure. A checked computation or realization
may provide runtime bits, and the compiler must never diagnose an axiom as a
missing provider.

An admitted total Boolean computation may define the proposition that its result
is true under the complete invocation-sensitive evaluation/denotation rules, not
an abbreviated purity checklist. A proposition is not implicitly an executable
condition. Binding a mathematical term creates no runtime demand by itself; the
demanding use, its type, and its realization decide executability.

## Executable realization

Checking an equation creates no runtime demand. At a use demanding execution,
substitute the actual parameters and erase proof-only dependencies. The
compiler must realize the equation when the remaining inputs, result,
operations and control decisions have checked executable meaning. Apply the
same rule transitively to demanded callees. Preserve the checked meaning,
including arithmetic, bounds, ownership, borrow origins and call contracts.
Reject an unrealizable demand at the use and identify the missing executable
dependency. Never synthesize runtime bits from an assumption or a proof.

Erased types, proof arguments, contracts and mathematical intermediates alone
do not prevent realization. Their validation and assumption dependencies
survive erasure. A mathematical partial application never creates a runtime
closure. Compile-time evaluation has its own
[invocation checks](../language/evaluation.md#invocation-admission).

A realizable declaration can satisfy a trait requirement, supply a static
callback or runtime machine value, or participate in `address_of` and Build
selection wherever its full contract, authority, representation and ABI
qualify. These uses demand the whole executable declaration. Calls through
a callable or requirement use its published interface. Selection alone
does not expose the implementation equation to a generic caller.

## Delivery controls

End-to-end tests from source through Terminal Psi to the independent checker
must include both valid cases and invalid controls for:

- direct unfolding versus an equally pure braced implementation, checked
  guarantees, and refusal of transitive effects or unjustified recursion;
- constrained full application versus missing premises and rejected prefixes;
- executable realization with erased dependencies, a compatible callback,
  and refusal of a mathematical assumption demanded as data or control;
- the flagship theorem instantiated with derived (not just named) universal
  evidence;
- `greater_than(limit)` under an enclosing symbolic parameter;
- dependent result substitution and nested shadowing;
- independent universe levels and stable inferred interfaces;
- maximum levels in both argument orders and after substitution, rejecting
  non-level operands and a result universe too small for either component;
- inferred and explicit reflexivity, dependent identity elimination into both
  sorts and computation at reflexivity, rejecting a base for the wrong endpoint;
- dependent records projected at their actual indices, rejecting a second
  field proved for a different first value;
- relevant witness bundles and strict squash elimination;
- admitted and refused choice, covering both direct use and branch
  materialization;
- an operational reset/callback rejecting proof-only supply, and missing machine
  arguments rejecting;
- partial mathematical applications accepted where a function is expected and
  rejected where a proposition or Boolean is expected;
- `|proof|::Empty` and `|proof|::absurd` into both `Type` and `Strict` targets
  (including expected-type propagation through dependent call arguments and
  rejection of unconstrained `absurd`), plus an ordinary fieldless record
  `data Tag {}` remaining inhabited rather than lowering to `Empty`;
- `|proof|::box`, `|proof|::unbox`, and dependent `|proof|::open_box` into both
  `Type` and `Strict` motives;
- `|proof|::squash` and `|proof|::open_squash` into `Strict` targets (including
  partial-application handlers and transparent alias unfolding) with a negative
  control rejecting witness extraction into `Type`.

General mathematical coverage, metatheory, and executable correspondence remain
separate obligations that these examples do not establish by themselves.
