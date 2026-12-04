# Mathematical proof contracts

Omega builds its proof system out of ordinary machines, contracts, data, traits,
and named conformances. The [mathematical foundation](foundation.md) fixes a
dependent core with proof-relevant identity and strict logical proofs;
[mathematical bindings](mathematical_bindings.md) define the source forms; and
[delivery obligations](#delivery-obligations) stay explicit.

## Machines and bundles

A machine's parameters bind its subjects, `requires` states its assumptions, and
`ensures` states the conclusions its body must prove. A caller must establish
the callee's `requires` under exact argument substitution before importing its
`ensures`. Writing a condition does not prove it, and failed proof search never
proves its negation.

Ordinary calls also follow
[local call summaries](../language/state_contracts.md#local-call-summaries): an
exact checked call inside the same verification unit may expose extra facts
proved from its body. Across verification units, every guarantee must appear in
the published contract. A written `ensures` remains both an obligation and a
minimum guarantee—local precision neither rewrites it nor strengthens an
abstract requirement. Published operational and ownership information keeps its
own rules. Under [entry inference](../language/state_contracts.md#private-entry-inference),
a written `requires` is complete even on private helpers.

The [call-precondition rule](../language/machines.md#call-preconditions) also
governs forming a mathematical result term, even when the caller ignores the
callee's conclusions. Proof-to-proof calls get no exemption. Named calls and
operators keep the same selected contract in every context: erasure,
normalization, or knowing the body is total never waives a call's `requires`.

### Data identity in facts

Ratified 2026-11-06: explicit core identity replaces the contextual
`proof-fact-data-equality` rule. `left == right` resolves to the same equality
operation in executable code, `requires`, `ensures`, and propositions. Using it
in a proof must satisfy the selected call's ordinary totality, termination,
observation/effect, and precondition rules. Type equality and primitive
relations (including cross-carrier integer comparisons) keep their existing
rules.

With `use {omega}/language/core/foundation.omg as proof;`,
`|proof|::Identity::<T>(left, right)` forms the foundation's proof-relevant
`Id T left right`. It is a sealed core declaration—not a keyword, operator,
executable Boolean comparison, or self-proving theorem. It keeps its core
declaration identity, typed subjects, and universe formation (copying its name
grants no privilege), and works for both proof-only and runtime types without an
`Equatable<T>` algorithm. Writing the claim does not prove it. On a type with no
selected executable equality, `==` rejects and the diagnostic suggests explicit
identity. Identity itself requires no runtime code.

For example, a generic algebra states commutativity as:

```omega
machine add_comm(a: T, b: T)
ensures |proof|::Identity::<T>(add(a, b), add(b, a));
```

This states identity of results regardless of any equality operator; each
implementation's theorem body must prove it.

### Record identity from field identities

For two values of the same concrete record type whose identity is determined by
its fields, the checker must derive `|proof|::Identity::<R>(a, b)` whenever
valid evidence establishes identity for every corresponding field of those exact
values. The proof body may be empty, and a cited theorem proving a missing field
identity works just like an entry requirement.

The checker builds a kernel `Id` proof by reconstructing both records from their
projections and substituting the field identities, and the kernel verifies it.
This uses only evidence valid at the goal and emits no executable comparison. An
opaque type parameter exposes no fields, and a visible subset of fields is not
enough when hidden or erased components also contribute to identity. Ordinary
visibility, value-version, and custody rules apply. For a descriptor, equal
descriptor values alone prove nothing about referenced storage contents or
access permission.

### Equality bridges and comparison facts

An executable equality fact does not license identity substitution on its own;
checked law evidence bridges the two directions explicitly:

| Law premise | Conclusion | Use |
| --- | --- | --- |
| Selected `equals(@a, @b) == true` | `\|proof\|::Identity::<T>(a, b)` | Substitute identical subjects under ordinary identity rules. |
| `\|proof\|::Identity::<T>(a, b)` | Selected `equals(@a, @b) == true` | Derive that comparison from identity. |

Core's `EqualImpliesIdentity<T>` and `IdentityImpliesEqual<T>` traits each
inherit `Equatable<T>` and add the theorem for their direction; a trait
inheriting both shares one `equals` member. Each law binds the final selected
implementation of `equals` (including generic arguments), and applying it to
`a == b` requires `==` to select that exact comparison.

Either evidence bound guarantees that its inherited `equals` is admissible in a
proof clause: every conformance must prove `reaches none`, no crash routes, and
termination for `equals`. A generic caller with evidence parameter `E` can then
call `E::equals(@a, @b)` in a clause and cite `E`'s theorem, whereas plain
`Equatable<T>` requires only an executable comparison. Check premises, subjects,
value versions, and assumption closure at every use. A cited standalone theorem
about the same applied comparison provides the same bridge.

Core synthesis proves either direction only when component laws justify it—never
granting identity substitution to IEEE float equality or to a structural
comparison containing a float field without extra evidence. For raw floats,
`a == b` is IEEE comparison while `|proof|::Identity::<f32>(a, b)` (or `f64`) is
exact same-format bit identity: IEEE equality equates `+0` and `-0` despite
different sign bits, and treats NaN as unequal to itself even though its bits
match itself. See
[float equality and source identity](../terminal-psi/mathematical_values.md#float-equality-and-source-identity).

For operands `x` and `y` of the same builtin computational integer type `T`
(`i<N>`, `u<N>` at any admitted width, `i`, or `u`), builtin `x == y` being true
proves `|proof|::Identity::<T>(x, y)`, and conversely. The comparison still
returns a Boolean. Cross-type comparisons such as `7i == 7u` are true, but
operands of different types cannot form one identity. See
[integer equality certificates](../terminal-psi/integer_certificates.md#same-type-integer-identity).

Synthesized structural equality is proof-transparent through its checked body: a
true record comparison implies each selected field comparison, and a true sum
comparison preserves tag agreement and the active payload case. This neither
turns IEEE field comparisons into identity nor unfolds invalid payload
projections, and synthesis must check all constituent calls. User-written
comparisons expose consequences only through checked contracts, cited evidence,
or admitted computation—never from their name or return type.

Repeated admitted pure calls to the same operation with identical unchanged
arguments evaluate to the same Boolean. Thus `requires a == b` proves an
unchanged `a == b` in the body true without either identity bridge. Any change
in argument values or observed referent versions, unaccounted external
observations, different operation selection, or failed admission invalidates
this reasoning. This is call congruence, not an assertion that every comparison
is reflexive.

A theorem-only machine has no Type result and needs no dummy witness return. A
Type-valued mathematical operation may describe a value without an executable
algorithm; it is neither a resultless theorem nor automatically executable. One
checked contract can serve runtime, compile-time, and proof uses when its types
and reach allow. Fact-only calls emit no runtime call or work.

Law, lemma, and theorem are roles played by ordinary declarations, not separate
declaration kinds. Inside a trait schema, `machine` always declares a selected
callable field—even if it returns nothing and has `ensures`. To hold
mathematical evidence instead, declare a field of that evidence type or add a
schema constraint; identity follows the declared type, not initializer spelling
or erasure (see
[record elaboration](../language/conformances.md#implementations-are-operation-records)).

Traits bundle operations, witnesses, and checked laws, and a named conformance
supplies the complete bundle. Neither a name, expected shape, nor nearby facts
can fill a missing law or pick an implementation. Preserve the full telescope,
trait application, and normalized row map.

No dedicated formula declaration or logical-result machine is needed: use
[parameterized top-level `let`](mathematical_bindings.md#named-mathematical-definitions)
to name reusable logical expressions.

## Mathematical values and quantification

Contracts support nested universal and existential claims and quantification
over arbitrary mathematical functions and predicates. Machine parameters provide
symbolic subjects, but enumerating executable declarations cannot stand in for
general quantification.

Use [explicit theorem parameters with named proof contracts](mathematical_bindings.md#logical-hypotheses-and-machine-use)
for universal evidence, and witness bundles plus squash for existence—no
quantifier keywords are added. Mathematical parameters range over terms; closed
top-level mathematical `let` definitions and prefix application build those
terms without making ordinary machine calls partial. Logical evidence can never
stand in for an operational implementation, even one that returns nothing and
reaches no service.

Proof-only values need not be executable: constructive witnesses can be bundled,
nonconstructive existence need not produce runtime witnesses, and choice or
other axioms keep their exact assumptions. Recursive mathematical data with no
finite runtime layout are proof-only by structure, not by a special type flag.

Noncomputability is separate from layout: a chosen member of a nonempty subset
of `u32` is a valid mathematical value, but cannot be materialized without a
checked algorithm or realization. The
[foundation's separate judgments](foundation.md#separate-judgments) govern this
boundary without new domain atoms or runtime provider search.

Runtime integers and addresses enter mathematical integer arithmetic via total
`embed`, preserving exact carrier range (including unbounded `i` and `u`,
independent of storage layout). Stripping a policy domain with `as` instead
selects Exact carrier arithmetic and keeps representability obligations.
Trapping arithmetic—including the `!`
[policy operators](../language/numeric_values.md#policy-operators)—cannot form a
proof term; a normal return of `!` establishes its operation-specific
mathematical result (for division, truncating integer quotient rather than
rational `/`). Floats project to
[FloatMeaning](../terminal-psi/mathematical_values.md#floatmeaning), preserving
signed zero, infinity, and NaN instead of treating all floats as rational.

Core builds proof-side `Real` from regular rational sequences, each pairing a
state with a named sampler. Projection checks regularity, and mutual convergence
identifies reals under the
[Cauchy quotient](quotients.md#cauchy-sequences-and-the-real-quotient).
Approximation theorems must explicitly connect `Real` specifications to
executable float code.

### Total arithmetic

Every term in a contract, domain predicate, or crash guard must be total.
Checking is per operation, not per binding: comparisons, equality,
classification, and total bitwise operations accept Trapping-qualified values,
whereas any arithmetic operation that can transfer control cannot form a proof
term and is never silently read as Exact or mathematical arithmetic.

Exact operations must discharge representability before formation. Wrapping and
Saturating must discharge primitive definedness outside overflow, such as a
nonzero divisor. A term may not use the enclosing condition to justify its own
formation. Switching to a cast or `embed` selects a different total reading;
they are not interchangeable.

Integer and address `embed` is injective on its exact source carrier, preserves
its range, mutates nothing, and allocates no storage. Computed operands keep
their selected policy—embedding a wrapped sum does not turn it into unbounded
addition—and later mathematical operators use their own meanings:
`embed(7u32) / 2` is rational `7/2`, whereas `embed(7u32 / 2u32)` is integer
`3`. These are typed values, not anonymous literal inference. Denotational calls
require a checked observation-free, reach-free, crash-free, terminating
invocation, not just a similarly named mathematical operation.

Here observation-free bars unaccounted external observations, not
[authorized stable reads of borrowed inputs](#borrowed-proof-inputs); the call's
meaning still depends on the borrowed state it reads.

A generic proof calling a static callable or conformance member must prove those
conditions from its requirement. Write `reaches none` when the requirement must
guarantee service-free execution: under
[deferred requirement reach](../language/effects.md#deferred-requirement-reach),
omitting it allows the selected implementation's reach row, and concrete pure
call sites cannot justify proof use inside an open generic body.

Builtin integer equality and order (including `i` and `u`) match the relation
between the operands' exact `embed` projections, even across different widths or
signedness. Authors need no explicit `embed` or cast to compare admitted runtime
integers; each projection keeps its source carrier and subject, and equal values
never identify their types. Proof and executable comparisons follow the same
[integer relation](../language/numeric_values.md#integer-equality-and-order).

`embed` is not an executable conversion. Booleans and non-integer carriers have
no integer embedding just because their operands are integers; floats use their
own projection.

All integer and address carriers embed into signed `Int`, so subtraction on
embedded values is signed even for unsigned sources. Exact conversion to `Nat`
requires nonnegativity. Ordinary `Nat - Nat` requires right <= left, whereas
`|nat|::saturating_sub` equals `max(left - right, 0)`. Because `Nat` includes
zero, exact `n - 1` needs `1 <= n` (not `1 < n`); being natural numbers alone
implies no order between two operands. `|nat|::subtract(left, right)` shares
`left - right`'s order premise, distinct from saturating subtraction, across
both proof and executable uses. Target-relative bounds keep their observation
dependency, and an exclusive one-past address bound may exist in proof
mathematics without fitting the runtime address carrier.

Named decisions `unbounded-computational-integers`,
`mathematical-exact-division`, and `explicit-landing-proof-int-peer` are defined
under [numeric values](../language/numeric_values.md#unbounded-computational-integers).
Mathematical `/` accepts `Nat`, `Int`, and `Rat` by exact rational inclusion,
and anonymous operands by their exact rational value. It always returns `Rat`
after establishing a nonzero divisor—neither constant folding nor an expected
result type changes that type. An anonymous integral result can land directly in
`Int` or `Nat` without acknowledging fractional intermediates, whereas a typed
`Rat` needs explicit exact narrowing for integer-only positions. No other
mathematical promotions are implicit.

For admitted computational division and remainder,
`embed(a / b) == |integer|::quotient(embed(a), embed(b))` and likewise for
`|integer|::remainder`, subject to the operation's policy and formation rules.
Signed quotient truncates toward zero, and remainder is zero or matches the
dividend's sign. Both stay available for number theory and are distinct from
rational `/`. Overflow policies apply to this integer result, never to rational
division.

Every nested term carries its own formation obligation: neither cancelling
`x / x` nor multiplying by zero proves a nonzero divisor, and a goal never
justifies its own formation. Symbolic variables, generic calls, and closed
constants follow the exact same rules—constant-only shortcuts do not satisfy
this contract.

For mathematical primitive result `M` and carrier bounds `[MIN, MAX]`, once
primitive definedness holds, each policy gives:

| Policy | Law |
| --- | --- |
| Exact | Formation proves `MIN <= M <= MAX`; embedded result equals `M`. |
| Wrapping | Embedded result equals width-specific wrapping of `M`. |
| Saturating | Embedded result equals `M` clamped to the carrier. |
| Trapping | A normal return embeds to `M`; the exact primitive trap predicate governs failure. |

Here `M` is the primitive's integer result (truncating quotient for division).
Unbounded `i`/`u` have no upper representability bound (`u` keeps
nonnegativity), and this table grants no modulus, finite endpoint, or overflow
policy to unbounded types.

The trap predicate is operation-specific—not a generic range check: division
includes zero and signed minimum divided by -1, while shifts and floats follow
their own [numeric rules](../language/numeric_values.md). The compiler fixes
each primitive's meaning; an authored crash guard only bounds possible failures,
checked by [crash coverage](../language/effects.md#guarded-crashes). `ensures`
governs normal returns, not crash paths.

### Borrowed proof inputs

Named decision: `shared-observation-denotational-content`, settled 2026-11-12.
A contract predicate may read borrowed metadata, ordinary fields beside
reference fields, and data reached through shared references whenever every read
has valid access, lifetime, and stability evidence. Admission checks what the
call actually reads, not whether an argument type contains a reference.
Admitting the predicate does not prove it returns `true`.

The same read and fact-validity rules govern records, slices, arrays, and nested
reference paths: reading `items.length` does not observe elements or referents,
and reading a scalar record field does not observe an unused sibling reference.
Input validity, loan, custody, and access rules still apply—an unread reference
cannot launder invalid storage or grant authority, nor does it taint unrelated
reads.

Reading through `held.slot` records both the referent and its observed value
version at every step along the path. Equal reference values do not imply equal
referent contents. Reusing a predicate's result requires the same admitted
operation, argument substitution, and valid observed state under
[fact validity](../terminal-psi/fact_validity.md#borrowed-read-dependencies).
After a permitted write, old facts describe the earlier captured value rather
than the updated referent. A shared loan guarantees stability for its valid
scope, never permanent immutability of everything reachable through it.

Helper calls propagate these dependencies through checked summaries: a
metadata-only summary invents no element dependencies, while unknown or
incomplete summaries stay conservative (never empty—missing read sets or empty
service reach never prove a call reads no storage). Potentially overlapping
writes or unproved correspondence block fact reuse; provably disjoint storage
keeps its facts.

External, device, and atomic reads keep their
[access contracts](../resources/access.md). Shared access alone never turns
externally changing memory into a constant: capture an authorized runtime read
and reason about the captured value, or prove a stability contract first.
Neither atomicity nor an unchanged pointer proves repeated reads match.

This rule lets proofs reason about valid borrowed runtime inputs—not materialize
them as compile-time constants. It adds no pointer escape, lifetime extension,
deep graph copying into evaluators, resource duplication, or forbidden
reference-bearing returns. Existing constant-evaluation, erasure, and ownership
rules stay in force, with no new keyword, reference type, or mandatory snapshot.

## Citation and induction

An ordinary statement call cites a checked theorem: the caller establishes its
`requires` under exact substitution before importing its `ensures`, and the
compiler erases fact-only calls. Imports never activate global rewrite rules;
diagnostics may suggest lemmas, but citations live in source.

A recursive citation may use its recursive contract only after establishing the
substituted premises and proving strict decrease on that exact edge under the
component's well-founded ranking. Descent licenses induction, never arbitrary
preconditions—there is no exemption from premise checking inside recursive
components, and a citation's conclusions can justify neither its premises nor
its own descent. This holds for resultless, discarded, and nested calls whenever
their conclusions are used. Mutual recursion requires a joint ranking; citation
cycles never justify themselves.

Proof and compile-time recursion may rank on mathematical structure. Runtime
recursion is tail-only and lowers to constant-stack iteration (non-tail runtime
recursion rejects), while transition backedges are jumps that may run
indefinitely. A guarded unsigned predecessor can bridge arithmetic descent and
structural induction, with each checker proving its own side rather than
inventing facts in the other domain.

Measure decrease, accessibility evidence, mathematical denotation, and loop
lowering are separate checks. Runtime iteration decides neither the logical
relevance nor the elimination rules of accessibility evidence.

## Identity, availability, and erasure

Statements, witness values, and derivation provenance stay separate. Logical
expressions keep exact binders, subjects, substitutions, and dependencies;
display names are neither truth nor proof identity. Distinct Type witnesses do
not merge just because they prove the same statement, whereas strict logical
proofs of the same complete application are definitionally irrelevant under the
[foundation](foundation.md#logical-proofs-and-mathematical-witnesses) without
merging provenance. Forwarding and repeated projection preserve the selected
Type witness identity.

Guarantees are path- and result-sensitive: every ordinary exit must prove its
conclusions, and callers import them only for the matching result case and
argument/result substitution. Validity is the intersection of referenced
occurrence and bundle scopes. Intersecting writes invalidate borrowed or
revisioned facts, and a bundle cannot turn a conditional fact unconditional.

Public trait requirements and private realizations keep separate contracts.
Replay reconnects requirement, owner-scoped application, realization, and call;
private strengthening neither becomes public nor picks a different executable
lowering family.

Relation applications keep independently bound left and right carrier-index
packs. Constructor lifts, dependency-ordered field relations, and transport
proofs stay in the rows justifying the operation. Callable telescopes use
positional identity; parameter names are diagnostic metadata only.

Erased logical facts carry no consumable authority or usage count, whereas
one-shot permissions stay affine or linear Type carriers even with zero runtime
layout. Erased Type witnesses keep identity, multiplicity, validity,
conservation obligations, and provenance. Neither erased kind gains runtime
storage or cleanup just by providing proof evidence.

Structural field rows keep authored relevance and exact normalized type
identity. Layout skips erased fields before ABI classification (they need not
enter the executable structural-type graph), while semantic fingerprints keep
them. Mismatched relevance or type rows reject.

### Explicit erased bindings

`[erased]` marks a binding occurrence, orthogonal to carrier multiplicity and
validity:

```omega
data Certified<T> {
    value: T;
    proof [erased]: Valid<T>;
}
```

An erased binding stays in checking and semantic identity, but creates no
runtime field, address, read, or cleanup. It may feed proofs or static
authorization, never runtime data or control. A zero-layout Type value is not
implicitly erased. Construction must supply the erased term unless a visible,
accessible nullary constructor determines it structurally—there is no general
implicit inhabitance or default-value search.

Evidence attached to executable work binds its exact operation, callee, result,
and specialization, never a second inferred call. Independent replay rejects
orphan witnesses, missing laws, altered substitutions, stale scopes, and wrong
runtime links. Erasure never erases transitive assumptions.

## Licensed normalization

Named decision: `stable-index-identity-and-compatibility`, ratified 2026-11-06.

Canonical index identity names declarations and specializations, whereas
compatibility evidence proves a value fits a receiving indexed type. Keep them
separate: a proof can equate two indices without renaming either application.
This replaces law-sensitive open-index identity and bounded distributive expansion
in identity.

This separation applies to signatures, conformance applications, generic
inference, specialization keys, and value transfers. Declaration matching uses
canonical identity; value admission may also consume a checked compatibility
proof. Neither failed search nor distinct canonical keys proves mathematical
inequality.

### Stable canonical index identity

Closed proof-static indices evaluate to canonical values through admitted
evaluation under their exact operations, expanding aliases transparently. Open
indices use one fixed, target-neutral expression profile with only four
simplifications:

- Fold fully closed subexpressions through admitted evaluation.
- Flatten a same-operation chain only when that exact core operation's profile
  licenses associativity.
- Sort operands by canonical encoding only when that profile licenses
  commutativity, keeping multiplicity and all unlicensed grouping or order.
- Drop a correctly typed neutral literal only in directions licensed by that
  operation's profile (a chain of only neutral elements keeps the typed neutral
  value).

These rules apply per exact core operation, carrier, and arithmetic policy—not
per token or carrier alone. The profile is closed and published with the core
contract; Build settings, imported theorems, trait extensions, and local facts
cannot extend it. User operations keep their exact applied conformance identity
and structural operands (their algebraic laws drive compatibility proofs, not
canonical rewrites), and forwarding to a core body does not give a wrapper a
core profile.

For core integer addition and multiplication, Exact and Wrapping license
associativity, commutativity, and neutral-element removal under their own
semantics: Exact still proves every authored intermediate representable, and
Wrapping keeps its exact modulus and carrier. Other policies need their own
licenses—for example, signed Saturating addition on `i8` is commutative but not
associative, since `(100 + 100) + -100` is `27` while `100 + (100 + -100)` is
`100`. Neither a primitive operand nor a policy name grants a blanket semiring.
Trapping arithmetic still obeys proof-term admission rules.

Canonical keys describe identity, not newly executed arithmetic. Key equality
never erases or discharges an authored expression's formation obligations, and
any new expression or call introduced in a proof owes its own preconditions and
totality. Simplifying `0 * (B + C)` cannot discharge an Exact overflow check on
`B + C`, and regrouping a key never authorizes executing a different partial
expression.

Canonical identity performs no distributive expansion, factoring, user-law
search, or budgeted expansion: symbolic `N + N` need not share a key with
`2 * N`. The fixed profile must be deterministic and idempotent, flattening and
sorting without multiplying terms (sorting is not claimed to be linear).
Compiler resource exhaustion stops compilation cleanly rather than returning a
partially normalized key.

All producers share one canonical encoding and ordering, preserving typed
leaves, carrier/qualification identities, exact selected operations and
applications, and ordered children—never arena handles, diagnostic aliases,
debug formatting, or hash-map iteration order. Profile/schema versions record
provenance; changing the profile is an explicit semantic migration, whereas
changing a proof-search budget leaves the profile intact. Changing an operation
or published contract stays an ordinary API change.

### Literal-linked index identities

`stable-index-identity-and-compatibility` narrows the 2026-11-03 decision of
this name: core-profile neutral removal may identify `Indexed<N + 0>` with
`Indexed<N>`, while for user algebras the same conversion is automatic proved
compatibility when checked laws establish it.

An abstract right-identity law
`|proof|::Identity::<T>(add(value, zero()), value)` combines with a checked
connection `|proof|::Identity::<T>(zero(), 0)` (with the literal in exact
carrier `T`); multiplication uses the matching law and connection to `1`. Each
proof requires only its own laws (not a full ring or semiring), left and right
identities stay separate, and user laws never rename signatures or
specializations even when automatic. Dropping a zero product separately requires
an annihilation law—unit laws and numeral spelling are not enough.

Consume direct and inherited law slots from the complete selected conformance
under exact applications and substitutions. Match checked proposition structure
and exact requirement identity—never requirement names, punctuation, or laws
borrowed from another conformance. Conditional laws require their premises at
each use. Generic reasoning uses published contracts without unfolding abstract
implementations into type identity; concrete connection proofs may use admitted
computation or theorem citation.

### Proved index compatibility

Resolve types, arithmetic policies, and exact operation selections first, then
use the ordinary prover to equate actual and receiving indices from core facts,
selected algebra laws, local equalities, and checked theorems. Automatic
discovery must emit checked evidence, and importing a theorem never activates
unrestricted global rewrite search.

Under an appropriate distributive operation, for instance:

```text
Buffer<A * (B + C)>
Buffer<A * B + A * C>
```

These open forms have distinct canonical keys, yet a checked distributivity
proof admits value transport with no authored cast or proof call when bounded
automation succeeds (or via a theorem citation when it does not). Transport
grants no unrelated predicate, ownership, layout-recast, or access authority,
and emits no runtime proof or conversion.

Selected user associativity, commutativity, literal connections, and
distributivity all operate here, citing their exact operations and law
applications—a law for one operation never rewrites another. Internal repetition
counts do not define abstract numerals: `N + N = 2 * N` requires the relevant
checked connection.

Mutual distributivity disables neither direction, and declaration identity picks
no universal expanded form. The prover applies whichever direction the goal
needs within its search budget and checked premises; cycles and failed searches
produce no evidence, and adding the reverse law never breaks an existing
forward derivation.

Automatic product expansion defaults to at most 64 resulting summands per
attempted expansion (counting terms, not normalization steps, integer magnitude,
or total proof work). Count prospectively before allocating under the licensed
operations, and record the measure and limit when curtailed. Root Build may
configure this limit via
[recorded proof-work policy](../build/configuration.md#proof-work-policy); it is
neither a type argument nor an expression annotation.

Curtailing expansion does not reject a well-formed index by itself. When a
required compatibility claim stays unproved, report that equality was not
established—naming the search limit and suggesting theorem citation—never that
the types are mathematically unequal. A direct theorem can still apply
distributivity to large operands without expanding them.

### Exact matching and evidence transport

Proved compatibility never merges declarations, selects an overload or
conformance, resolves an ambiguous generic argument, or renames a specialization
key. Declaration matching stays canonical; compatibility applies only when
admitting an explicitly supplied value. Authors who need identical keys can use
a shared canonical expression or transparent alias.

Named decision: `same-family-record-transport`, ratified 2026-11-14. Once a
record value is explicitly selected, checked index compatibility can admit it at
another application of the same originating record schema—for both ordinary data
and [implementation records](../language/conformances.md#implementations-are-operation-records)—via
existing typed initializers, assignments, arguments (including explicit static
arguments), and returns. No transport keyword, implicit implementation search,
or forwarding machine is added. For example, an ordering on buffers indexed by
`N + N` can serve the same ordering schema at `2 * N` once index equality and
the full receiving contract are proved, without matching canonical keys and
without building a `Reindexed` wrapper conformance.

Corresponding fields match by originating declaration, not name or signature.
Transport checks the dependent record in dependency order so later field types,
evidence, and constraints refer to the actual transported earlier fields: a law
about the selected comparator stays about that comparator, not a hypothetical
destination comparator. Identity-sensitive fields, layout facts, access
provenance, and custody obligations need their own justification; index
compatibility never equates unrelated domains, resource occurrences, schemas, or
declarations. User-defined equality supports transport only through checked
identity correspondence, never a bare true Boolean.

Callable fields keep their selected machine, static application, and requirement
binding. Receiving arguments must satisfy that operation's contract, and its
results and guarantees must satisfy the receiving contract (preconditions,
effects, progress, loans, and resource obligations). A selection
[bound](../language/conformances.md#binding-a-machine-to-a-requirement) at one
application of a requirement crosses to a provably equal application of that
same requirement declaration without rebinding—machine and requirement
declaration stay fixed. Because
[authority routes](../resources/authority.md#requirement-and-exact-machine-routes)
name requirement declarations rather than applications, transport neither grants
nor removes route authority, and never crosses between distinct requirement
declarations even with identical contracts.

A generic body transports only from index equalities proved by its own premises,
checked before specialization so favorable later specializations cannot repair
an unjustified generic transport.

Owned transport obeys normal move/copy and cleanup rules and does not itself
grant a mutable loan at the receiving type. A mutable view keeps the source
owner's validity, dependent evidence, requirement bindings, and custody
obligations; writes must preserve or restore them before handback under
[restoration rules](../language/ownership.md#borrowed-storage-invariant-windows).
A replacement callable fitting only the receiving view cannot remain in source
storage; if compatibility or restoration cannot be proved, the view rejects.

Transport requires compatible representations and calling shapes and emits no
runtime test, allocation, conversion, or forwarding call (use a checked adapter
when runtime adaptation is needed). Closed runtime-selected callables keep their
descriptors; open families keep their runtime-materialization restrictions.

The transported record's identity is its destination schema application plus its
actual relevant field values, with callables keeping their machines and
requirement bindings. Proof discovery adds no hidden brand and merges no
canonical keys; proof-relevant evidence fields keep their ordinary identity
rules, and transport does not make all equality witnesses interchangeable.

Distinct symbolic indices may yield distinct specializations, while closed
indices evaluating to the same canonical value share a key. Code deduplication
is a separate optimization, not promised by identity policy, and raising search
budgets never changes declaration selection or specialization identity.

Within one compilation, retain the checked compatibility judgment across generic
substitution and lowering so specialization reuses it rather than rediscovering
the proof. It stays bound to its proposition, subjects, selected operations/laws,
and premises; record transport also records source/destination applications,
dependent-field correspondence, and mutable handback obligations. Chained
transports keep the original selections and bindings—intermediate applications
are not new bindings.

Published Psi records the judgment's semantic question, definitions, and exact
dependencies. Under
[Psi admission](../terminal-psi/product.md#publication-and-separate-consumption),
host authorization of the trusted producer's exact artifact allows reuse without
rediscovery or replay (neither a theorem identity nor a recorded success grants
that trust). A smaller receiving discovery budget does not block reuse, though
loading/preparation exhaustion still rejects as a resource error. Publication
changes neither canonical identity nor declaration selection.

Acceptance for same-family record transport:

- Equal-index records with compatible operations and laws cross static aliases,
  explicit generic arguments, ordinary calls/returns, and closed runtime
  selections without replacement member declarations.
- Dependent evidence stays tied to actual selected fields; wrong-operation laws,
  unproved index equalities, and conflicting exact machine/type-key promises
  reject unless independently proved.
- A transported member still invokes through its original requirement, so domain
  routes naming that requirement keep accepting it, while presenting a selection
  under a different requirement declaration rejects even with an identical
  contract.
- A generic body whose premises prove the index equality transports; the same
  body without that premise rejects even if every specialization would satisfy
  it.
- Valid mutable handback accepts, while leaving a destination-only replacement
  or stale dependent evidence in source storage rejects; transport neither
  copies nor drops linear custody.
- Unrelated schemas, distinct resource identities, and incompatible layouts or
  calling shapes gain no admission; checked adaptation handles cases outside
  this rule.
- Published and separately consumed Psi preserves selections, requirement
  bindings, and dependent relationships, rejecting missing or altered evidence;
  proof-search budgets never rename keys, and admitted executable cases agree
  between native and Psi execution.

### Bounded canonical index normalization

The 2026-11-03 decision `bounded-canonical-index-normalization` and its
`mutual-distributivity-no-expansion` exception are superseded (this anchor stays
for old links). Use
[stable canonical identity](#stable-canonical-index-identity) and
[proved compatibility](#proved-index-compatibility); 64 is a configurable search
default, never a canonical-key cutoff.

## Axioms and receiving policy

A theorem's meaning includes its calculus and exact transitive assumptions.
Axioms are selectable, never mandatory library truths, and a dependency cannot
accept assumptions for its consumer. Inconsistent assumptions can prove false
statements—derivation checking never certifies consistency—and mathematical
admission never silently grants runtime-safety or artifact-acceptance authority.

Compute assumption closure over the full reachable checked declaration graph
(statements, types, bodies/evidence, and referenced declarations), independent
of whether conversion unfolds definitions. Normalization, irrelevance, and
erasure cannot drop recorded dependencies, while unused declarations and
discarded search attempts are not dependencies just by sharing a package.
Checked evidence classifies mathematical axioms explicitly; result-bearing
axioms are never ordinary missing provider slots.

Unproved facts enter only through admission-bearing boundary contracts and root
grants, never scattered unchecked assumptions. A bodyless boundary machine's
`ensures` is an axiom claim until admitted, not a checked theorem. A receipt
binds human policy to a domain-separated digest of the exact provider plan,
generic machine template, or nongeneric contract; compact report fingerprints
cannot settle admission.

A generic axiom over a machine binder spends its grant on the normalized
template and required machine contract; instances keep that contract identity
without spending another grant. Instance-specific trust uses a nongeneric
admitted fact.

A deferral waives one generated obligation, creates no reusable fact, is pinned
to its site, warns on every build, and cannot cross package release. Permanent
claims require a reviewed boundary contract that packages cannot self-grant.

Own-package boundary claims work during development with a standing warning
until granted; imported claims stay inert until the consumer grants them.
Development use is neither consumer nor release acceptance. A provider-slot
grant covers only its exact selected plan—unselected or partial candidates
never inherit it just by implementing the same requirement.

Any boundary claim the checker refutes against established bounds, domains, or
accepted statements rejects even when granted; Build cannot override a refuted
postcondition by assuming a provider relationship.
[Native borrows](../resources/native_borrows.md) trust specific storage and
aliasing premises at the operation—a false premise can invalidate proofs about
that storage—without supplying a mathematical axiom.

### Admission and runtime diagnostics

Admitted claims are trusted without mandatory runtime checks. Runtime
checkability is not required for admission, and toggling diagnostics changes
neither grants nor assumption closure. Omega commits to no automatic assertion
insertion, runtime proof execution, or special proof-build mode, nor must
authors manually replace automatic instrumentation.

Authors may still test providers or write ordinary executable checks. A test can
catch a violation on observed runs, but passing tests prove neither admission
nor universal correctness. A meaningful test cannot rely on the tested claim or
its consequences—a post-call check that already follows from admitted guarantees
may be optimized away.

To validate a guarantee instead of trusting it, omit that guarantee from the
boundary contract and check it in executable code on the success path. Calling,
storage, lifetime, and observation safety still need their own premises—dropping
one disputed guarantee does not make foreign execution untrusted or safe by
default. Validation proves facts only about its exact observed subjects, not a
universal provider promise, and a post-call check cannot undo external effects
or contain provider corruption.

[Requirement-based tests](../build/testing.md) follow the same rule: registering
them changes execution roots, not facts available to checking or optimization.
Passing tests grant no admission and prove no universal claim, and mandatory
verdict checks stay separate from optional diagnostic assertions.

[Build-level behavior exclusions](../build/behavior_exclusions.md) let a
composition prove the absence of named crashes, services, or physical authority
classes despite wider public allowances. Assertions stay ordinary checked code
with eager arguments (no new assertion primitive or crash cause), and a
checking/no-op requirement cannot promise that normal return proves the
condition. Exclusion evidence neither validates admitted assumptions, inserts
mandatory runtime checks, nor narrows public API contracts.

Checked proof evidence records theorem identity, cited lemmas and premises,
normalization licenses, derivation/checker version, and trust/deferral closure.
Deterministic normalization owns identity; stronger search may prove more claims
without renaming them. Terminal obligations follow
[fact-validity rules](../terminal-psi/fact_validity.md).

## Required automatic discharge

Named decision: `required-automatic-discharge`, settled 2026-11-10;
[the design draft](../../drafts/designs/required_automatic_discharge.md) records
the conformance work. Because an unproved obligation rejects the program, what a
checker proves unaided determines which programs compile. Every conforming
checker must therefore discharge one specified set of obligations—the floor—with
no cited lemma and no hint. A checker may prove more, never less.

```omega
machine get(items: @[u8], i: u64, n: u64) -> u8
requires i < n
requires n <= items.length
{
    items[i]             // floor: i < items.length by order reasoning
}

machine area(count: u32, size: u32) -> u32
requires count <= 1000
requires size <= 1000
{
    count * size         // floor: the product is at most 1,000,000
}
```

The floor is defined by what follows logically, not by a specific search
algorithm.

**Premises.** All facts valid at the obligation's program point under
[fact validity](../terminal-psi/fact_validity.md): enclosing entry requirements,
default- and named-domain predicates of established subjects, path branch and
pattern facts, completed-call guarantees, exact local definitions, and each
integer subject's carrier bounds.

**Record identity.** The
[field-identity rule](#record-identity-from-field-identities) is required
whenever valid premises prove every field identity needed to reconstruct both
records. When evidence is missing, report which field's identity is unproved.

**Order reasoning.** An order atom compares two integer terms with `<`, `<=`, or
`==`, where each term is a literal, a subject, or a subject plus or minus a
literal, read as mathematical integers. A subject is an exact value or place,
including projections like `items.length`. An order-atom goal—or `!=` implied by
a strict inequality—is in the floor when it follows in integer arithmetic from
the premise order atoms. Checkers must be complete for this fragment: arbitrary
transitivity chains, equality substitution, adding a literal to both sides,
switching between `a < b` and `a + 1 <= b`, and contradicting unreachable paths.

**Range propagation.** Each integer defined by add, subtract, multiply, divide,
remainder, shift, or cast receives bounds from its operands' tightest
order-reasoning literal bounds, once in definition order, via
[`IntegerAffineBound`](../terminal-psi/integer_certificates.md#integeraffinebound).
Those bounds feed back into order reasoning. Any
[canonical scalar goal](../terminal-psi/integer_certificates.md#canonical-scalar-goals)
(such as exact-operation representability or a nonzero divisor) established by
these bounds is in the floor.

**Case splits.** Split any disjunctive premise whose atoms share a subject with
the goal; the goal is in the floor if it is in the floor on every arm, up to 64
arm combinations per obligation.

**Outcomes.**

| Obligation | Result |
| --- | --- |
| In the floor | Accepted by every conforming checker under every proof-work policy; rejecting it is a checker bug, not a resource diagnostic. |
| An order goal that does not follow from the order atoms in scope | Rejected as "does not follow from the premises in scope", with a counterexample assignment satisfying the premises and violating the goal (a statement about the premises, not the program). |
| Anything else not established | Reported as not established (add a premise, branch, cite a lemma, or use automation beyond the floor); exhausted search reports a resource diagnostic. |

**Cost.** Order reasoning and range propagation run in polynomial time in the
machine body size, so the floor has no search allowance and ignores the
[proof-work policy](../build/configuration.md#proof-work-policy) while still
counting as compiler work.

**Evidence.** Floor discharges emit the same kernel-checked certificates from
the [elementary rules](../terminal-psi/integer_certificates.md#elementary-certificate-rules)
as any other proof; the floor specifies what must be proved, not how it is
represented.

**Beyond the floor.** General linear combinations, nonlinear facts beyond
propagated ranges, and quantified or window facts lie outside the floor. A
checker may still prove them under its proof-work policy, making such source
checker-dependent; [`--floor-only`](../build/command_line.md#checker-conformance)
restricts automatic discharge to the floor and reports every obligation needing
more.

## Certified elaboration and review

Source gives a proof strategy rather than every primitive step. Local
computation, constructors, branch facts, contract extraction, and licensed
decision procedures may stay implicit, provided checking produces verified
evidence under exact premises. Theorems, conformances, boundaries, and other
provenance-bearing dependencies stay explicit in source even when unique.

The checker may replay a specified total procedure, whereas partial or heuristic
search must emit evidence checked without repeating the search. Any replayed
normalizer is trusted checker code unless it produces a lower-level certificate
(totality alone never proves soundness). Normalization cites its exact
conformance and laws and inherits their full assumption closure.

Local checking may emit a kernel certificate verified against the exact
question; artifact encodings may carry it, though receipt grants no authority
and requires no replay. Build review synopses from that checked certificate and
its source-attribution metadata—never from a separate reconstruction—reporting
certificate identity, recursive components, implicit closure rules, cited laws,
and trust closure. The synopsis explains; the complete certificate and checked
question stay authoritative.

[Quotients](quotients.md) governs representative independence, selected theorem
roles, constructor relations, executable observers, and published
correspondence.

## Delivery obligations

The [foundation](foundation.md) defines the mathematical model, and
[mathematical source forms](mathematical_bindings.md) govern binding,
substitution, universe inference, checked logical evidence, and
witness/assumption integration.

Swapping axioms inside one calculus never makes two different calculi
compatible. These source forms preserve evaluation, erasure,
assumption-tracking, and verifier-obligation rules, authorizing neither
arbitrary checker plugins nor retired formula-naming syntax.

Local proof formats, a tactic-machine API, and remaining Real/approximation
libraries are separate or deferred work, not substitutes for implementing the
selected foundation; any new semantic or trust choice they raise goes to the
owner queue first.

The [native inductive profile](inductive_profile.md) and
[set-quotient interface](quotients.md#set-quotient-foundation) are selected, but
claiming their guarantees requires combined metatheory, encoding correctness,
kernel checking, and library proofs—neither a mechanical rewrite nor a few
passing proofs proves mathematical completeness.
