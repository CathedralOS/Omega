# Relations and quotients

A relation is a mathematical condition, not necessarily an executable test.
Forming a quotient requires a selected equivalence proof, and every lifted
operation requires a selected proof that its domain and result do not depend on
which representative was chosen. The stored representative is never observable
as quotient meaning.

This specification builds on [general proof logic](contracts.md)—proof-static
carrier families, relation expressions, witness/law bundles, and explicit
conformances. [Mathematical bindings](mathematical_bindings.md) provide
arbitrary relation terms, logical hypotheses, and existence evidence without new
quantifier keywords. The [foundation](#set-quotient-foundation) gives the
kernel judgments. [Quotient evidence in source](#quotient-evidence-in-source)
specifies the corresponding Omega operations. Neither grants arbitrary runtime
value-to-type computation or layout.

The set-quotient foundation below is an assumption-bearing interface: it adds
no primitive quotient reductions or general higher inductive types to the
[selected foundation](foundation.md). Every law, interpretation, and executable
adapter must be checked under the stated assumption policy before claiming its
guarantee.

## Set-quotient foundation

This section uses kernel mathematics, not new Omega syntax. Start with
`Carrier : Type carrier_level` and `Relation : Carrier → Carrier → Type relation_level`, plus selected proofs that every `Relation(left, right)`
is a mere proposition (any two inhabitants are propositionally equal, not
necessarily definitionally irrelevant) and that `Relation` is an equivalence relation.
The carrier `Carrier` need not be a set.

For a proof-relevant relation, an author may explicitly select its boxed
squash, `Box(Squash(Relation(left, right)))`, in relevant `Type`. This is not implicit witness
erasure: original witnesses and their dependencies stay distinct wherever kept,
and the quotient's laws govern the selected relation.

The quotient type is `Quotient(Carrier, Relation) : Type max(carrier_level, relation_level)`, with no universe lowering. Its
identity depends on the carrier, relation, and level application, not on which
equivalence or mere-proposition proof was chosen. The carrier is opaque: its
declaration provides no record destructuring, no recursor from a private
representative, and no executable provider.

| Required item | Exact obligation |
| --- | --- |
| `project : Carrier → Quotient(Carrier, Relation)` | Maps a representative to its quotient class. |
| `setQuotient` | `isSet(Quotient)`: for all `first, second : Quotient` and `first_proof, second_proof : Id Quotient first second`, `Id (Id Quotient first second) first_proof second_proof` (propositional, not definitional proof irrelevance). |
| `sound` | For all `left, right : Carrier`, `Relation(left, right) → Id Quotient (project(left)) (project(right))`. |
| `effective` | For all `left, right : Carrier`, `Id Quotient (project(left)) (project(right)) → Relation(left, right)`, yielding evidence of the exact selected relation. |
| Dependent elimination | Builds a section into a set-valued family from representative cases and the transport coherence below. |
| Point computation | A relevant identity relating the section at `project(representative)` to its case; adds no conversion rule. |

For any checked level `motive_level`:

```text
Motive : Quotient → Type motive_level
sets : (element : Quotient) → isSet(Motive(element))
on_representative : (representative : Carrier) → Motive(project(representative))
coherence : (left right : Carrier) → (related : Relation(left, right))
    → Id (Motive(project(right))) (transport(Motive, sound(related), on_representative(left))) (on_representative(right))

elim(Motive, sets, on_representative, coherence) : (element : Quotient) → Motive(element)
beta(Motive, sets, on_representative, coherence, representative) :
    Id (Motive(project(representative))) (elim(Motive, sets, on_representative, coherence, project(representative))) (on_representative(representative))
```

The final argument to `elim` applies the resulting section. Elimination targets
only set-valued families, not arbitrary higher types; `coherence` states coherence, and
set-valued fibers make parallel transport proofs propositionally unique without
adding proof-irrelevance conversions. Strict-valued properties use the reference
core's boxing and unboxing rules.

The interface admits these carrier, operation, and law declarations as named
mathematical assumptions, including effectivity. A checked derivation may supply
a law instead, keeping its own assumption closure. Never silently use
univalence, function/proposition extensionality, or resizing to call a law
assumption-free. The
[HoTT quotient development](https://hott.github.io/Coq-HoTT/coqdoc-html/HoTT.HIT.quotient.html)
illustrates this transport-based interface, but its effectivity proof relies on
univalence; Omega imports neither its private-inductive representation nor its
computational rules into the kernel.

Checked terms derive the following from the interface without adding default
axioms:

- Ordinary `lift`, via a constant set-valued family and representative
  congruence.
- Coverage: `Squash(Σ (representative : Carrier). Id Quotient (project(representative)) element)` for every `element : Quotient` (without
  allowing representative extraction).
- Proposition-valued induction, via set-valued elimination and boxing where
  needed.
- Pointwise uniqueness of sections that agree on projections (equating whole
  functions still needs an extensionality justification).

When the selected relation is a boxed squash, effectivity returns that boxed
existence evidence and unboxing yields `Squash(Relation(left, right))`—never an original `Relation`
witness or an executable extraction. Quotient setness also never erases the
identities or assumption dependencies of relation witnesses elsewhere.

## Quotient evidence in source

For a fully applied quotient `Q` with carrier `A` and selected relation `R`,
mathematical bindings can name `Q` and project `a: A` with `a as Q`. The
following proof-only operations use the exact carrier, relation application,
universe levels and checked evidence of that declaration. Resolve these by
declaration identity. An unsupported relation must be diagnosed, never
replaced with equality on the carrier. Distinct quotients and indexed data
can occur in the same signature.

### Evidence for a quotient

- `Quotient::sound::<Q>(a, b, related)` takes `related: R(a, b)` and proves
  `|proof|::Identity::<Q>(a as Q, b as Q)`.
- `Quotient::effective::<Q>(a, b, same)` takes that identity and returns
  `R(a, b)`. It requires the selected mere-equivalence evidence and an
  admitted or derived effectivity law. A boxed squash stays a boxed squash.
- `Quotient::set_proof::<Q>()` supplies `setQuotient`. Applied to two values
  and two proofs of their identity, it proves the proofs identical. It says
  nothing about setness of `A`. The ordinary transparent definition
  `IsSet(Q)` in `core/proof/relation.omg` expresses this type by applying
  `IsMere` to each identity type. Its name has no compiler privilege.

### Dependent elimination

In a mathematical definition, write
`Quotient::eliminate(value, motive, sets, on_representative, coherence)`.
Infer `Q` from `value` or write `Quotient::eliminate::<Q>(...)` to check the
value against an explicit quotient type. Reject ambiguity and disagreement.
The result has type `motive(value)`. The arguments implement the
[dependent elimination judgment](#set-quotient-foundation) in this order.

1. `value` has type `Q`.
2. `motive` maps each quotient value to a type at a checked level.
3. `sets` proves each such type is a set.
4. `on_representative(a)` constructs a value of type `motive(a as Q)`.
5. For every `a`, `b` and `related: R(a, b)`, `coherence` equates
   `on_representative(a)` transported along
   `Quotient::sound::<Q>(a, b, related)` with `on_representative(b)` in
   `motive(b as Q)`. Setness alone does not prove this equation.

`Quotient::beta::<Q>(a, motive, sets, on_representative, coherence)` takes
the representative and the same four checked arguments. It proves identity
in `motive(a as Q)` between that eliminator at `a as Q` and
`on_representative(a)`. Use this evidence for rewriting. Neither this law
nor the point equation for a lift changes definitional equality.

### Induction in proof machines

Use a resultless citation to prove a particular proposition about arbitrary
quotient values. For example, in `core/math/real.omg` the theorem
`sum_classes` takes two regular sequences and equates the projected sums.

```omega
public machine add_comm(left: Real, right: Real)
    ensures |proof|::Identity::<Real>(add(left, right), add(right, left))
{
    Quotient::induct::<sum_classes>(left, right);
}
```

`Quotient::induct::<theorem>(arguments...)` checks one unambiguous goal
against an explicitly selected, checked, bodyful theorem subject to the
[theorem eligibility rules](#lifting-operations) and ordinary
[citation rules](contracts.md#citation-and-induction). For each quotient
argument paired with a representative formal, introduce an arbitrary
representative of the exact carrier and specialize the goal at its projection.
Keep other arguments unchanged. Require at least one such quotient position.
Compose the rule for any number of positions, preserving argument order,
dependent indices and repeated uses. Reject ambiguous substitutions.

Establish every instantiated premise and check the cited conclusion against
the specialized goal. Use the checked point equations of the actual
`define` or `lift` application, including any argument and result adaptations.
For `add_comm`, one equation on each side relates the call on projected
inputs to the projected result of `sum_representative`. An unrelated
operation or a stronger unproved premise cannot discharge the goal.

Derive induction from elimination. A `Strict` goal uses boxing and unboxing.
A relevant goal needs checked evidence that each target is a mere
proposition, which supplies coherence after transport. For identity in
`Real`, quotient setness supplies this evidence. Identity in an arbitrary
type supplies no such guarantee. Never infer function extensionality or
general proof irrelevance when composing inductions.

All six operations preserve the transitive assumptions of their types,
arguments and cited laws. They expose no representative, add no runtime
calls, and confer no executable realization. Transport, squashed coverage
and pointwise uniqueness are ordinary mathematical derivations.

Source tests must cover both commutativity laws on `Real`, a three-input
law, and a dependent set-valued result carrying data, with checked coherence
and its point equation. Reject a swapped theorem, an unmet premise, an
unjustified mere target, missing setness or coherence, and any attempt to
extract a representative. Check both acceptance and refusal under the
applicable assumption policy.

## Representative layer and executable realization

Representative operations, equivalence proofs, and congruence proofs work
independently of quotient assumptions. A receiver that rejects quotient
assumptions must still accept representative-level results whose closure uses
none (while still applying policy to any other assumptions).

Proof-only values may appear in mathematical computation, but quotients are not
always proof-only: the representation and materialization rules below still
apply. Axiomatic operations provide no algorithm even when their result has a
runtime layout; evaluation and native code require checked computation or a
corresponding realization. Proof computation, runtime representation, and axiom
admission are separate judgments.

Acceptance tests pair a quotient operation with its representative-level theorem
under a policy refusing quotient assumptions, exercising conversion-independent
transitive assumption closure across helper types and statements. They must also
reject representative-sensitive observation, illicit squash extraction, missing
set-valued elimination evidence, and unjustified universe lowering.

### Execution through ordinary checked bodies

Quotient operations execute through ordinary checked bodies and calls rather
than a dedicated quotient engine. Elaboration preserves the public operation,
its contract, and its mathematical identity, lowering the representative
implementation and licensed argument/result adaptations onto existing executable
representations. The correspondence is
[checked, not retained](#quotient-correspondence-judgment).

Any generated wrapper gets a stable derived identity and goes through ordinary
machine-body checking and lowering. Direct expansion versus a wrapper is an
engineering choice, and inlining is an optional optimization never required for
correctness. Backends need no special `Quotient::define` or `Quotient::lift`
execution path.

Congruence and forward-precondition transport theorems justify the chosen calls
and adaptations. They are resultless evidence, not executable witnesses or
runtime dictionaries; authored representative code and checked adaptations do
the runtime work, and keeping a theorem never manufactures code. The compiler
must verify how the executable body connects to the public operation rather than
inferring it from a matching name or the mere presence of a proof evidence record.

Only runtime-relevant execution or requested materialization demands an
executable representation and implementation. Valid proof-only correspondence
metadata still checks normally without making an otherwise executable module
non-executable, while any demanded operation without a justified realization
rejects. Mathematical formation, equality, and proofs work without algorithms
for equality, canonicalization, or representative extraction, and add no new
quotient reduction rules.

## Families, relations, and evidence

For a carrier family `Family` with complete typed index pack `Index`, a heterogeneous
relation has the shape `Relation<LeftIndex, RightIndex>(left: Family<LeftIndex>, right: Family<RightIndex>)`. Its subjects are
values, not bare index symbols. A relation may instead share one pack and
require equal indices; no global `index`/`phantom` role on carrier parameters
decides this. Different families never match, and empty telescopes form the
nullary case.

Without an authored heterogeneous relation, structural lifting requires equal
static arguments, though a chosen relation may relate different policies or
encodings. Normalized relation expressions, binders, and dependencies fix
semantic identity; choosing a different proof implementation does not redefine
the relation.

A heterogeneous family enters the set-quotient interface through its total
carrier over the admissible index telescope:

```text
TotalCarrier = Σ (index : IndexPack). Family<index>
TotalRelation((left_index, left), (right_index, right)) = Relation<left_index, right_index>(left, right)
```

The checker verifies the pack's dependent fields and universe levels without
erasing them from mathematical identity or resizing them. A homogeneous
fixed-pack application uses `Family<Index>` directly. Formation requires explicitly
selected laws proving both equivalence and that every instance of the exact
selected relation is a mere proposition. For a proof-relevant relation, select
its boxed squash—with the
[foundation import](mathematical_bindings.md#importing-the-mathematical-foundation)
aliased as `proof`, write `|proof|::Box<|proof|::Squash<Relation(left, right)>>`. Quotient
formation checks the relation as written: the kernel's boxed-proposition theorem
proves any two witnesses equal, and the selected conformance must still prove
reflexivity, symmetry, and transitivity. This interpretation adds neither
runtime storage for arbitrary index packs nor representative extraction.

Relation laws come from explicit named closed conformances—never suffix lookup,
visibility, declaration order, or bare exact-requirement satisfiers:

| Property | Required laws |
| --- | --- |
| Equivalence | Reflexivity, symmetry, transitivity. |
| MereRelation | Any two witnesses of the same relation application are equal. |
| MereEquivalence | The inherited laws of Equivalence and MereRelation. |
| Preorder | Reflexivity, transitivity. |
| Partial order | Preorder and antisymmetry. |

Generic selection follows the explicit-argument and closed-map rules for
[named conformances](../language/conformances.md#declaration-and-selection).

Each law quantifies its index packs independently: symmetry maps `Relation<LeftIndex, RightIndex>(left, right)`
to `Relation<RightIndex, LeftIndex>(right, left)`, and transitivity composes `Relation<FirstIndex, SecondIndex>(first, second)` and `Relation<SecondIndex, ThirdIndex>(second, third)` into
`Relation<FirstIndex, ThirdIndex>(first, third)`. Equivalence inherits its laws without redeclaring them. Swapping
one valid proof conformance for another changes proof provenance, not relation
or quotient identity.

Like every conformance, a named proof implementation owns its full telescope:

```omega
TogetherEvidence<machine Left, machine Right> satisfies ConvergenceEvidence<Left, Right>
requires machine Left(index: Nat) -> Rat;
requires machine Right(index: Nat) -> Rat;
{
    // one closed row for every inherited requirement
}
```

It has a package-root identity and the same normalized row keys as executable
implementations, with no data subject and no special subjectless marker. Trait
arguments never infer the implementation telescope, and static-machine examples
do not replace general mathematical function/predicate binders.

Bundles carry witnesses and laws together: repeated projection recovers the same
witness, while two convergence proofs may pick different moduli. Statement,
witness, and derivation identity stay distinct, and nonconstructive existence
under axioms need not yield an executable witness. Outcome, substitution, scope,
erasure, and trust rules follow [proof contracts](contracts.md).

### Cauchy sequences and the Real quotient

Core represents a rational sequence as a state paired with a statically selected
sampling machine (abbreviating the core paths for `Nat` and `Rat`):

```omega
data Sampler<State> = machine(state: State, index: Nat) -> Rat
    reaches none;

data Sequence<State, const At: Sampler<State>> {
    state: State;
}
```

The sample at index `index` is `At(sequence.state, index)`, and each selected sampler must
admit a [mathematical denotation](../language/evaluation.md#invocation-admission)
on all inputs. For a constant sequence, the state is a rational `constant_value` and the
machine `repeat(constant_value, index)` returns `constant_value` for every `constant_value`. In a proof, a theorem can
store a mathematical function from natural numbers to rationals as the state,
with `apply` sampling it at `index`. The field `State` and sampler parameter `At` cover
both patterns; see
[mathematical function types](mathematical_bindings.md#universes-and-mathematical-function-types).

Core exports one `Real` type with no universe parameter. Projecting
`Sequence<State, At>` into `Real` requires `State` to belong to `Type<0>`, which both
`Rat` and the function type from `Nat` to `Rat` satisfy.

A proof can still compute samples from a value `source` living in a higher universe
by fixing `source`, defining `sample(index) = At(source, index)`, storing `sample`, and selecting `apply`.
For example, a pair of `Element : Type<0>` and a value of type `Element` lives in `Type<1>`
and cannot be stored directly as the sequence state, whereas the resulting
function from `Nat` to `Rat` can.

For example, an addition proof can use a
[transparent equation](mathematical_bindings.md#mathematical-application)
over a pair of packed sample sources.

```omega
machine added(pair: PackedPair, index: Nat) -> Rat =
    rat_add(sample(pair.left, twice(index)), sample(pair.right, twice(index)));
```

`added(pair)` has type `Nat -> Rat` in `Type<0>` even when `PackedPair`
belongs to a higher universe. This stores a mathematical function as sequence
state without constructing an executable callback. The regularity proof still
applies to that exact sequence.

Projection requires regularity of the exact sequence: for positive indices `first_index`
and `second_index`, its samples must lie within `1/first_index + 1/second_index`. Two regular sequences may use
different state types and samplers; proving their samples converge together
identifies their projections via quotient soundness.

Because the [total carrier](#families-relations-and-evidence) stores each state
type `State : Type<0>`, it lives in at least `Type<1>`. The
[set-quotient rules](#set-quotient-foundation) fix the universe of `Real` from
the levels of this carrier and the convergence relation, and require the
selected equivalence laws.

## Formation and representation

Every closed quotient application selects one closed `MereEquivalence<Carrier, Relation>`
conformance whose four laws apply to that exact carrier and relation. For
example, when `sign` classifies representatives:

```omega
machine same_sign(left: Representative, right: Representative) -> |core|::Type<0> =
    |core|::Identity::<Representative>(sign(left), sign(right));

data Sign = Representative % same_sign
requires same_sign satisfies MereEquivalence<Representative, same_sign> as SameSign;
```

<a id="generic-quotient-selection"></a>

A generic quotient names the applied relation after `%` and the applied
conformance after `as`. For example, this declaration identifies sequences of
each element type by length:

```omega
data SequenceLength<Element> = Seq<Element> % same_length<Element>
    requires same_length<Element> satisfies MereEquivalence<Seq<Element>, same_length<Element>>
    as SameLength<Element>;
```

For `SequenceLength<u8>`, the carrier is `Seq<u8>`, the relation is
`same_length<u8>`, and `SameLength<u8>` must supply all four laws for that pair.
The checker rejects any application whose conformance fails to close at those
arguments or proves laws for a different carrier or relation.

Core defines the fourth law using a
[named mathematical definition](mathematical_bindings.md#named-mathematical-definitions)
whose dependent arrows bind two witnesses of the same relation application:

```omega
machine IsMere<level: |core|::Level>(Proposition: |core|::Type<level>) -> |core|::Type<level> =
    (first: Proposition) -> (second: Proposition) -> |core|::Identity::<Proposition>(first, second);

public trait MereRelation<Carrier, Relation: Carrier -> Carrier -> |core|::Type> {
    machine proofs_agree(left: Carrier, right: Carrier)
    ensures IsMere(Relation(left, right));
}

public trait MereEquivalence<Carrier, Relation: Carrier -> Carrier -> |core|::Type>:
    Equivalence<Carrier, Relation> + MereRelation<Carrier, Relation>
{}
```

These examples elide universe levels. Both parents take the same function `Relation`,
whose result universe is independent of the carrier's universe. `Equivalence`
still requires only reflexivity, symmetry, and transitivity. Given closed parent
implementations `equivalence` and `mere_relation` at the same arguments, a library can assemble
the four fields using ordinary
[inherited fields](../language/conformances.md#construction-and-inherited-fields):

```omega
MereEquivalence {
    reflexive: equivalence.reflexive,
    symmetric: equivalence.symmetric,
    transitive: equivalence.transitive,
    proofs_agree: mere_relation.proofs_agree,
}
```

For `Sign`, the checker accepts the guarantee of `proofs_agree(left, right)` as
mathematical evidence and applies it to arbitrary `first, second: same_sign(left, right)` to
derive `|core|::Identity::<same_sign(left, right)>(first, second)`. It rejects a conformance
proved for a definitionally unequal relation on the same carrier. Erasure does
not prove this law. The law discharges the mere-proposition premise of
[effectivity](#set-quotient-foundation), while effectivity itself still needs
its named admission or a checked derivation.

The selected conformance contributes proof dependencies, while the relation
determines quotient identity for a given carrier and level application. Casting
an exact carrier value with `as Quotient` is the only way to construct a
quotient; struct and case literals cannot build one directly. Proving `Relation(left, right)`
identifies the quotient images, not the underlying representatives.

Construction does not normalize: it may keep the chosen representative and its
ABI unchanged, while suppressing every synthesized observer (structural
equality, hashing, ordering, serialization, reflection, matching, and
representative extraction). Only a checked quotient operation can expose an
observer; an unchanged ABI never bypasses semantic opacity.

Ordinary constant materialization may emit the retained representative without
canonicalizing it, so equivalent constants need not have identical bytes. Stable
serialization, public representation, canonical const-index identity, structural
interning/hashing, and reproducible raw-bit observation all require a proved
canonical form; see [materialization](../language/constants.md#materialization).

Quotient carriers exclude affine/linear Type content and owned or routed
custody, because equating distinct authority or lease occurrences would launder
custody through logical equality. Supporting custody-bearing carriers would
require an occurrence-preserving relation interface; proof irrelevance and
result congruence are not enough.

Mathematical equality may depend on selected axioms, which stay transitive
dependencies for consumers to accept. A checked-only policy rejects admitted
laws, and a conformance wrapper cannot strip assumptions. Formation and lifting
have no special rules for Rat, Real, Cauchy sequences, moduli, or convergence—
those belong to libraries.

## Lifting operations

Every lifted operation explicitly names a representative machine `Operation` and a
checked resultless congruence theorem. Equivalence alone permits no operation,
and Omega has no ambient theorem search, runtime proof dictionary, or second
witness-selection mechanism.

The compiler derives the expected theorem schema from the exact `Operation` application,
argument correspondence, input relations, and requested result relation. Each
quotient-bearing argument becomes a left/right representative pair; each
pass-through argument uses one shared binder across both calls. The theorem must
assume the selected relations and legality of both calls, then prove result
congruence. Both calls must denote under the theorem's own premises before any
caller supplies a public precondition. Extra premises, a finer relation,
redirected calls, missing or duplicate representatives, or rebound shared
arguments reject—checking an explicit selection never performs discovery.

Let `PublicPrecondition` be the public quotient precondition and `RepresentativePrecondition` the representative
precondition. The owner writes `PublicPrecondition`; implementation changes cannot rewrite it.

| Form | Required correspondence |
| --- | --- |
| `Quotient::lift<Operation, Congruence>` | The complete exact/arithmetic judgment proves `PublicPrecondition -> RepresentativePrecondition` for every admitted representative application. |
| `Quotient::lift<Operation, Congruence, Transport>` | One selected resultless theorem proves the complete ordered implication schema. |
| `Quotient::define<Operation, Congruence>` | `PublicPrecondition <-> RepresentativePrecondition`, position-preserving arguments, matching modes/multiplicities, and unchanged result flow on every normal exit. |

Once all obligations hold, `lift` allows explicit adaptation, constants,
omission, permutation, duplication, and result computation. A supplied transport
theorem is authoritative even when automation could prove the implication; a row
never mixes automatic and theorem-supplied transport. `define` checks normalized
IR rather than source syntax and rejects any argument or result adaptation with
a hint to use `lift`. For partial `Operation`, the universally checked forward
implication establishes legality for both representatives with no extra public
biconditional surface.

The selected theorem must be bodyful, checked, pure, crash-free,
non-suspending/nonblocking, and terminating; a boundary or admitted declaration
cannot fill that slot. Fact-only use emits no representative pairs, runtime
calls, dictionaries, or work charges. Recursive theorem citations still obey the
strict-edge [induction rule](contracts.md#citation-and-induction). Representative
machines must be pure and terminating with only semantic preconditions and
normal results observable; effectful lifting would require a relation over full
behavior because result congruence cannot equate I/O or crashes.

Each operation keeps one canonical role-ordered theorem collection: every form
has one `Congruence`, and only three-argument `lift` also has one
`ForwardPreconditionTransport`. Identity includes the role discriminant, exact
selected application, role-specific correspondence, and common eligibility.
Missing, extra, duplicate, reordered, or unknown roles reject, and there is no
reserved reverse-transport role. Selection and provenance belong to the
operation (never varying by call site). Publication keeps the public operation,
`Operation` application, exact relations, positional correspondence, form, and
contract/result-flow evidence.

## Executable observers

Logical quotient equality needs no decision procedure. Executable equality is
unavailable until a named quotient-owned operation proves `DecidesEquivalence`:
`equals(left, right) == true <-> Relation(left, right)`. Representative independence alone is too weak
because a constant-false function satisfies congruence.

That exact checked law from the named conformance may fill the lift's theorem
slot; combined with equivalence it yields congruence, so the author need not
prove both. Quotient formation does not bind `==`; an ordinary fixed-operator
declaration binds that token to the named operation.

Other observers require both representative independence and their own semantic
laws, not one generic substitute: ordering proves its ordering laws, a canonical
representative proves equivalence and idempotence, and hashing proves equal
hashes on equivalent values (without requiring equal hashes to imply
equivalence). Where no named role interface exists, the operation's checked
contract carries its law.

## Constructor relations

A relator binds independent left/right packs, with one shared pack as its
homogeneous case. A container owner may offer several named checked policies,
and the quotient owner selects one per relation/container-family pair, recording
it in semantic identity. No ambient default or conformance priority fills a
missing pair.

Transparent nondependent products derive structural lifting recursively from
field relations. A coarser selected lift needs a checked implication from
structural lifting; opaque constructors publish that bridge explicitly, keeping
all assumptions visible to receivers.

Dependent fields lift in dependency order: relate earlier witnesses first, then
normalize dependent applications under those facts. Strict logical proofs of the
same application may use proof irrelevance, whereas Type witnesses and relevant
identity proofs need explicit equality or transport (erasure provides neither).
A coarser witness relation requires an authored transport theorem from the
quotient owner who chose it; without sufficient transport, an opaque interface
cannot be lifted.

Erased fields stay in this analysis. A relation depending on erased Type content
has no derived runtime decider unless checked evidence shows the runtime-relevant
projection determines that content; otherwise the compiler reports the exact
undetermined component. Proof irrelevance never identifies different proposition
applications.

## Diagnostics and publication

Failures pinpoint the exact broken requirement: expected theorem schema or
application, public-to-representative implication, reverse implication for
`define`, argument position or mode, result-flow exit, or equality soundness/
completeness direction. A missing automatic implication points to explicit
transport; observing a representation points to a named lifted operation;
effectful, nonterminating, or custody-bearing requests name the unsupported
behavioral or occurrence relation. Diagnostic reconstruction grants no
proof evidence or execution authority.

### Quotient correspondence judgment

Validation admits monomorphic total faithful `define` requests and
transport-backed `lift` requests with congruence and forward-transport evidence.
It checks the public callable, selected application, theorem roles, relations,
eligibility, representative-ordered runtime argument map (`lift` may select,
permute, repeat, or omit public parameters, whereas `define` keeps positions),
and checked normal-result flow—including finite state forwarding that preserves
the public telescope positionally. Substituted, missing, reversed, extra, or
role/payload-mismatched evidence rejects.

This correspondence is a checking judgment only: Terminal Psi does not keep it,
and it creates no executable operation. Runtime demand follows
[ordinary checked-body realization](#execution-through-ordinary-checked-bodies).
