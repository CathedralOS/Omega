# Kernel metatheory

This document states the metatheory of the mathematical proof kernel under the
[unified native inductive profile](inductive_profile.md#native-inductive-declarations).
Like section 4 of the reference paper, it argues directly over the kernel's
typing, conversion, and declaration rules—it is a paper-level metatheoretic
argument, not a mechanized proof.

## Calculus and checking judgments

The checking judgments are:

| Judgment | Meaning |
| --- | --- |
| `Σ ⊢ ok` | declaration `index` checks under prefix `0..index` |
| `Σ; Δ; Γ ⊢ term : TypeTerm` | typing under signature `Σ`, level arity `Δ`, and context `Γ` |
| `Σ; Δ; Γ ⊢ left ≡ right : SharedType` | typed conversion at shared type `SharedType` |
| proof evidence `Σ; Δ; Γ ⊢ term : TypeTerm` | signature check, context formation, then type checking |
| assumption closure | exact transitive assumption set over stored statements and bodies |

Terms cover `Variable`, `Sort` (`Type level` relevant / `Strict level` irrelevant),
`Pi`, `Lambda`, `Apply`, `Sigma`, `Pair`, `Fst`, `Snd`, `Two`, `TwoZero`,
`TwoOne`, `CaseTwo`, `Id`, `Refl`, `IdEliminate`, the strict layer (`Empty`,
`EmptyEliminate`, `Squash`, `SquashIntro`, `SquashEliminate`, `Box`, `BoxIntro`,
`BoxEliminate`), and `Constant{declaration, levels}`. Universe levels are `Constant`,
`Parameter(index)`, `Successor`, and `Maximum`—no `imax`, matching the predicative
core. Native inductive type formers, constructors, and recursors are ordinary
`Constant` references whose declaration kinds (`Inductive`, `Constructor`,
`Recursor`) are validated as a contiguous block.

Weak-head reduction `term ⟶ reduced` charges one budget step per rule along head spines
only:

- δ: `constant(levels) ⟶ body[levels]` for a definition constant `constant`; assumptions, inductive
  type formers, and constructors stay neutral.
- β: `(λ. body) argument ⟶ body[argument]`.
- π: `fst ⟨first, second⟩ ⟶ first`; `snd ⟨first, second⟩ ⟶ second`.
- ι-Two: `caseTwo(Motive, zero_branch, one_branch, zero) ⟶ zero_branch`; `… one ⟶ one_branch`.
- ι-Id: `J(Motive, base, target, refl Carrier source) ⟶ base`.
- ι-Ind: `Inductive_family.rec(levels) parameters motives minors indices (Constructor_case(constructor_levels) parameters fields) ⟶
  minor_case fields hypotheses` in one step, where each recursive field `field` of type
  `Π(binder : Domain). Inductive_target parameters target_indices` contributes induction hypothesis
  `λ(binder : Domain). Inductive_target.rec(levels) parameters motives minors target_indices (field binder)` (or
  `Inductive_target.rec(levels) parameters motives minors target_indices field` when the field has arity 0).
- ι-unsq: `unsq Target handler (sq Carrier value) ⟶ handler value`; `sEmpty_rect` has no constructor to fire
  on.
- ι-unbox: `unbox Motive handler (box Proposition proof) ⟶ handler proof`.

Public conversion first checks that `SharedType` is a type, then checks `left : SharedType` and
`right : SharedType`, sharing one context and the caller's single step budget. A malformed
shared type errors before operand checking, and an ill-typed operand always
raises a typed error—even when reduction, reflexivity, or strict irrelevance
would otherwise mask it. Internal typing continuations reuse their
already-checked premises and compare directly without re-entering the public
judgment.

Like type inference and type checking, public conversion requires a well-formed
context and signature (which proof evidence verification checks first, as described
under context validity below). It never accepts an unchecked context.

Once the shared type `SharedType` is verified to be a type, conversion `left ≡ right : SharedType` runs
in stages:

1. **Strict proof irrelevance:** if `SharedType`'s sort is `Strict`, both sides convert
   immediately—decided solely by the *shared type's* sort, never term shape.
2. **Reflexivity and weak-head normalization:** try a reflexivity shortcut,
   weak-head normalize both sides, then try reflexivity again.
3. **Head-matched typed recursion:**
   - `Pi` and `Sigma` compare componentwise, checking the codomain under an
     extended context.
   - `Lambda` compares at a `Pi` shared type; typed function eta runs in both
     directions at a `Pi` shared type.
   - `Pair` compares at a `Sigma` shared type; pair eta runs in both directions
     at a `Sigma` shared type.
   - Neutral spines (`Apply`, `Fst`, `Snd`, stuck
     `CaseTwo`/`IdEliminate`/`EmptyEliminate`/`SquashEliminate`/`BoxEliminate`, and stuck native
     recursor applications) compare at inferred types.
   - `Id`/`Refl`/`Squash`/`SquashIntro`/`Box`/`BoxIntro` compare at the shared
     type's structure.
   - Sorts compare by decidable level equality; assumption, inductive, and
     constructor constants convert only for the same declaration with equal
     level instantiations.

Type checking checks introduction forms against the expected head constructor
rather than comparing whole inferred types: `Pair` checks componentwise against
`Sigma` (instantiating the codomain with the first component), and `Lambda`
against `Pi` converts its annotation against the expected domain and checks its
body against the codomain in the extended context. That `Lambda` rule lets a
binder body check against a dependent `Sigma` componentwise—without it,
inference would produce a non-dependent pair type that cannot convert to the
tagged family.

## Structural properties

**Weakening.** If `Σ; Δ; Γ ⊢ term : TypeTerm` and `Γ'` inserts a well-formed binding into
`Γ`, then `Σ; Δ; Γ' ⊢ ↑term : ↑TypeTerm` under the induced shift. By induction on the
derivation: every rule reads variables through de Bruijn context lookup, which
shifts stored bindings by `index + 1`, while signature and level arity do not
depend on binders. Context extension is the single-binder case; de Bruijn
shifting increments the cutoff under binders while keeping constants and level
arguments fixed.

**Term substitution.** If `Σ; Δ; Γ, binder : Domain, Γ' ⊢ body : ResultType` and `Σ; Δ; Γ ⊢ argument : Domain`,
then `Σ; Δ; Γ, Γ'[binder := argument] ⊢ body[binder := argument] : ResultType[binder := argument]`. By induction on `body`'s derivation:
the variable case uses lookup plus weakening on `argument`, and every other case
follows by congruence because de Bruijn substitution distributes over all
formers and shifts the argument by binder depth at each use, making variable
capture impossible. This lemma discharges both β-preservation and
dependent-codomain instantiation in application checking.

**Level substitution.** Any judgment checked at level arity `arity` holds at every
well-formed instantiation of its parameters. By induction on the derivation:
level instantiation rewrites only `Sort` payloads and `Constant` level
arguments, which typing rules only scope-check. A parametrically checked
declaration is therefore sound at every instantiation, justifying instantiated
`Constant` statements.

**Context validity.** Every binding in a checked context is a type under its
prefix. Proof evidence verification checks the sort of each context binding under
its prefix before extending, and signature checking checks each declaration
closed under its level arity so any free variable is rejected.

## Preservation

If `Σ; Δ; Γ ⊢ term : TypeTerm` and `term ⟶ reduced`, then `Σ; Δ; Γ ⊢ reduced : TypeTerm`, by cases on the
reduction step:

- δ: the definition's body checked at its statement under the signature prefix,
  and level substitution preserves typing of the instantiated body.
- β: inversion of application and lambda typing plus the substitution lemma.
- π: inversion of componentwise pair checking.
- ι-Two: each branch checked at `Motive zero` or `Motive one`, matching the eliminator's
  inferred type on that constructor.
- ι-Id: typing `J` already verified `endpoint ≡ recorded` (which for `refl Carrier source`
  is `source`), so base `base : Motive source (refl Carrier source)` has type `Motive target (refl Carrier source)` up to
  conversion—the standard modulo-conversion shape for typed equality.
- ι-Ind: inductive-block validation checks that each recursor's stored type
  converts to the kernel-computed eliminator type and that each constructor
  returns the target inductive at uniform parameters. When
  `Inductive_family.rec(levels) parameters motives minors indices (Constructor_case(constructor_levels) parameters fields)` reduces,
  recursor reduction applies `minor_case` to `fields` and the recursive induction
  hypotheses, reaching `motive_family indices (Constructor_case(constructor_levels) parameters fields)` by the
  substitution lemma.
- ι-unsq: the eliminator has type `Target`, and `handler value : Target` by application because
  `handler`'s domain converts to the squashed carrier and `value` checked at that carrier.
- ι-unbox: the eliminator has type `Motive scrutinee` for scrutinee `scrutinee`; when `scrutinee = box Proposition proof`,
  `handler` of type `Π(proof : Proposition). Motive (box Proposition proof)` yields `handler proof : Motive (box Proposition proof)`.

## Normalization

Well-typed terms strongly normalize under `⟶`, so weak-head normalization—the
only reduction conversion runs—terminates on them, at the level of the reference
paper's section 4:

- The base two-layer calculus (sorts, Π, Σ) is the predicative sMLTT fragment
  covered by the paper's reducibility argument; strict irrelevance acts in
  conversion, not reduction.
- `sEmpty`/`sEmpty_rect`, `Squash`/`sq`/`unsq`, `Box`/`box`/`unbox`: the strict
  redexes (`unsq Target handler (sq value) → handler value` and `unbox Motive handler (box proof) → handler proof`) fire only on
  matching introductions as projection-shaped steps, while `sEmpty_rect` never
  fires because `sEmpty` has no constructors. Strict unit is derived
  (`sUnit := Π(_ : sEmpty). sEmpty`), adding no former.
- `Two`/`caseTwo`: reduction fires only on the two constructors; `Two`'s
  reducibility candidate consists of its two constants.
- `Id`/`J`: reduction fires only on `refl`; the candidate for `Id Carrier left right`
  interprets proofs as `refl` (when `left ≡ right`) or neutrals—the standard model of
  intensional identity without K.
- Native inductive types: `Inductive_family.rec` fires only on a matching constructor `Constructor_case`
  of its block and recurses only on strict subterms validated strictly positive,
  with predicativity enforced by level ordering. Strong normalization follows
  from the standard reducibility-candidate construction for strictly positive
  predicative inductive families.
- Typed function eta and strict collapse live in *conversion*, not reduction, so
  they cannot cause diverging reductions; the conversion termination argument
  below accounts for them.
- δ-unfolding terminates independently: prefix-checked signatures strictly
  decrease the greatest reachable declaration index on every unfold, forbidding
  recursive definitions.

This justification is paper-level, not mechanized, matching section 4 of the
reference paper. Soundness does not rely on normalization; normalization makes
conversion decidable in principle.

## Conversion is a decision procedure

**Termination.** On two terms checked at `SharedType`, typed conversion terminates absent
the step ceiling, by lexicographic measure on (structure of `SharedType`'s weak-head
normal form, compared terms):

- Weak-head normalization terminates by the argument above.
- Strict collapse, sorts, nullary constructors, and mismatched heads return
  immediately.
- `Pi`/`Sigma` recursion descends into subterms of `SharedType`.
- Lambda-lambda and both eta rules at `Π(input : Domain). Codomain`/`Σ` recurse at `Codomain` or a
  component, shrinking the *type* (which makes function eta terminate even
  though `function input` is larger than `function`; typedness is essential because only the
  shared type authorizes the descent, and a strict `Pi` already collapsed).
- Neutral-spine cases and their type-inference calls recurse on strict subterms
  at inferred types.

**Soundness.** Under a well-formed signature and context, typed conversion
succeeding proves both operand typing judgments and implies `left ≡ right : SharedType`
declaratively: every branch implements either a declarative rule (strict
irrelevance, congruence, pair eta, typed function eta, reflexivity) or weak-head
reduction plus transitivity. Returning `false` on mismatched canonical heads is
the complementary correctness check, not an equality claim.

**Completeness.** On well-typed inputs, every declaratively convertible pair is
accepted: the reduction rules are orthogonal—each left-hand side has a distinct
head pattern (`Apply`∘`Lambda`, projection∘`Pair`, eliminator∘constructor, or
definition constant) with no critical pairs—so reduction is confluent and
weak-head normalization yields a canonical head. The comparison clauses exhaust
all normal-form pairs at a shared type: distinct canonical heads never convert
(former injectivity follows from confluence and having no rule equating
formers), neutrals never convert to canonical forms, and neutrals reduce to
spine equality at inferred types. Eta triggers at the exact `Pi`/`Sigma` shared
types where declarative eta applies.

**Resource ceiling.** A shared step budget makes conversion total on all inputs:
exhaustion returns a typed step-ceiling error (never `false` or a hang). Public
conversion charges both operand checking and comparison to that single ceiling
without refreshing it. Under a well-formed signature and context, the checker is
therefore *sound and bounded-incomplete*: a valid conversion past the ceiling is
refused, never misdecided. Stack-depth exhaustion likewise fails cleanly as a
typed error instead of aborting the process, without altering the calculus or
its metatheory.

**Decidable level equality.** Level comparison compares `max`-normal forms
(constant floor plus per-parameter successor offsets with constant-floor
absorption). Two normal forms match exactly when they define the same function
over the naturals; because associativity, commutativity, idempotence of `max`,
distribution of `succ`, and floor absorption form the free algebra for this
signature, the decision is complete—no level solving, and distinct parameters
never convert.

## Declarations and exact assumption closure

Prefix discipline enforces the declaration model: a `Constant` can cite only
strictly earlier declarations, so self- and forward-references reject, recursive
definitions cannot exist, and δ-unfolding terminates by decreasing declaration
index.

Assumption closure is *exact* by construction: reference collection walks the
stored statement and body syntax of every reachable declaration and returns all
transitively reachable assumption indices—the [foundation](foundation.md)'s
"complete reachable checked declaration graph". Because it inspects stored
terms rather than post-conversion forms, a theorem whose statement names an
axiom-dependent definition keeps that assumption even if its proof never unfolds
the definition. Whether a receiver accepts that closure is policy outside the
kernel.

## Native inductive declarations and scheme correspondence

Under the [unified native inductive profile](inductive_profile.md#native-inductive-declarations),
plain recursive data, ADTs, value-indexed families, and mutually recursive
blocks declare directly as contiguous blocks
(`[Inductive_0..Inductive_{family_count-1}, Constructor_0..Constructor_{constructor_count-1}, Inductive_0.rec..Inductive_{family_count-1}.rec]`):

- **Formation:** each `Inductive_family` checks under the signature prefix and ends in a
  relevant `Type(family_level)`, sharing a uniform parameter prefix across the block.
- **Constructors:** each `Constructor_case` checks with the block's inductive type formers in
  scope, enforcing universe predicativity (level ordering against `family_level`), strict
  positivity of all recursive occurrences, and a return type of
  `Inductive_family parameters indices`.
- **Recursor:** each `Inductive_family.rec` must match the kernel-computed dependent
  eliminator type, with motive in `Type(motive_level)` (relevant only; strict targets route
  through `Box`).
- **Computation:** `Inductive_family.rec(levels) parameters motives minors indices (Constructor_case(constructor_levels) parameters
  fields) ⟶ minor_case fields hypotheses` reduces *definitionally* in one step, including
  for neutral arguments and ω-branching recursive fields.

The [quotient](quotients.md#set-quotient-foundation) scheme keeps its admitted
and derived declarations separate: the seven interface axioms (`Quotient`, `project`,
`setQuotient`, `sound`, `effective`, `elim`, `beta`) are named assumptions with exact
statements, while `transport`, `idTrans`, `transportConst`, and `lift` are
checked definitions derived from them. Because `beta` is a relevant `Id` rather
than a conversion rule, a quotient's representative cannot be extracted. No
other quotient declaration is admitted—for example, a lift whose result also
depends on a premise about the class needs a function-valued motive and hence
function extensionality, which the calculus omits, so the kernel provides none.

**Bounded proof evidence denotation.** Bounded proof evidence denotation is an
untrusted elaborator: it emits a mathematical proof evidence record that the kernel
re-decides from scratch, reducing soundness to the kernel's own judgment. Atoms
map to `Type 0` assumptions, scalar `Equal` to `Id` over its carrier,
connectives to `Σ`/tagged sums/`Π`, and decided non-reflexive primitives to
named decision assumptions.

Every proof evidence rule family translates cleanly:

- **Propositions, equality, and integer orders.** Propositional rules and
  identity symmetry/transitivity (including `ContentConservation`) elaborate to
  kernel terms. Liftable scalar integers and `IntegerMath*` share `Int` and its
  identity type, so `Equal`↔`IntegerMathEqual` citations need no conversion
  axiom. Integer order rules apply one fixed roster of laws. Value-equation
  transport uses identity elimination in exact replacement contexts (including
  multiple equations and connective binders): both statements expand through the
  same definitions, transporting the premise forward and the goal backward, and
  reversal reuses the original occurrence context so matching terms elsewhere
  stay untouched. Integer-order substitution applies fixed endpoint-substitution
  laws.
- **Booleans.** Booleans map to `Two` (false = zero, true = one). Negation and
  Boolean equality use `caseTwo` truth tables without new axioms or rules;
  Boolean equality applies one closed lambda so nested operands are stored once
  rather than duplicated into both arms. Proposition equality stays `Id Two`,
  unknown Booleans stay distinct constants, and Boolean operations without a
  checked denotation stay opaque. When bounded normalization reduces a reflexive
  equality to `Truth`, `refl` proves the expanded result before value equations
  transport it back (without claiming to prove every neutral Boolean identity).
- **Binary numerals, discreteness, multiplication order, and powers of two.**
  `Int` and `Nat` are native inductive declarations in the mathematical core
  with checked definitions for addition, subtraction, multiplication, binary
  numerals (`zero`, `double`, `odd`, `negate`), order (`<=`, `<`), and
  `pow2` (`2^exponent` for `exponent >= 0`). Fixed scalar literal magnitudes use shared
  signed binary definitions over `zero`, `double`, `odd`, and `negate` (larger
  closed values keep opaque exact-value interning). Outward discreteness,
  inward discreteness, open `left < right ⊢ left + 1 <= right`, `IntegerMultiplyOrder`, and
  `IntegerPowerOfTwoOrder` derive directly from checked theorems in the
  inductive integer theory without rule-instance axioms. All four float rules
  (`IeeeFloatOrderChain`, `FloatMeaningNormalization`,
  `FloatIntegerConversion`, and `IntegerFloatExact`) likewise derive directly in
  the mathematical core without rule-instance decisions, using checked
  `IeeeOrderLaws` theorems, proof-producing congruence closure over IEEE
  meanings, exactness projection / nonzero-finite identity transport, and
  explicit `(s, e)` significand-exponent witnesses respectively.
- **Exact subtraction and correlated add/sub bounds.** Exact scalar subtraction
  translates compositionally over `Int`, including overflowing and nested terms.
  Subtraction order uses fixed subtraction-by-zero and right-antitonicity laws
  plus endpoint transport; representable closed differences keep canonical
  numerals and prove order by binary comparison; contradictory positivity uses
  strict irreflexivity and empty elimination. Correlated unsigned subtraction
  derives its zero lower bound from self-zero and non-strict right-antitonicity.
  Open mathematical subtraction and addition share the scalar operations when
  their children denote (falling back to prior opaque identity if denoting a
  skipped child would hit a resource refusal, while whole closed-term refusals
  still reject). Correlated addition lower/upper bounds use addition
  monotonicity, subtraction cancellation, and equality transport (oriented by
  denoted identity since normalization can flip endpoints); when a correlated
  difference collapsed to numeral `numeral`, an interned numeral-operation equation
  `add numeral right = sum` replaces applicative `add (sub sum right) right`. Correlated subtraction
  reuses this machinery with the two `add`/`sub` adjunctions
  `add left offset ≤ right → left ≤ sub right offset` and `right ≤ add left offset → sub right offset ≤ left`, reversing a
  closed sum's `add expression right = numeral` equation where needed. No arithmetic law becomes
  definitional conversion, other open operations stay opaque, and recursive
  evaluator preflights may revisit prefixes (shallow storage does not guarantee
  linear checking cost).
- **Add/subtract definition and direct affine bounds.** Exact-add definition
  bounds combine operand bounds via `first_low ≤ first_high → second_low ≤ second_high → add first_low second_low ≤ add first_high second_high`,
  transport onto `result` via the cited `result = left + right` equality, and land on the
  literal endpoint via `add left_bound right_bound = combined_bound`. Each operand reshapes its evidence: `≤`
  stands, operand-to-literal `Equal` uses `EqualityToLessOrEqual` in either orientation, literal
  addends use `refl`, and `Truth` over an open addend uses an interned carrier
  membership assumption `IntLe carrier_min operand_term` or `IntLe operand_term carrier_max` (quantifying over
  all `Int` would be false). Unrepresentable bound literals keep the instance
  fallback. Direct `IntegerAffineBound` add projects both conjuncts from its `Σ`
  premise directly onto `add` (keeping the fallback if the endpoint sum
  overflows numerals); direct subtract flips the right operand's direction and
  applies `first_low ≤ first_high → second_low ≤ second_high → sub first_low second_high ≤ sub first_high second_low` plus `sub left_bound right_bound = combined_bound`, covering
  `(Exact, Carrier)` boundaries and negative bounds on unsigned carriers.
- **Rule-instance fallback.** Other rule families (other bound and
  correlated-root witnesses, transport through opaque operations, reversed
  identities inside connectives, and extra Boolean normalization) denote a
  *rule-instance decision*: an assumption constant
  `Π(_ : ⟦premise₁⟧). … . ⟦conclusion⟧` re-decided during denotation by the same
  shared decision judgment the bounded checker runs, applied to the denoted
  premises. The assumption closure then records the exact arithmetic or
  conversion step. Source invalidity, unsupported valid encodings, and producer
  defects stay distinct outcomes; exhausting the optional transport producer's
  construction allowance falls back to this explicit assumption-bearing route
  without claiming an unchecked derivation.

### Assumed laws of the integer model

The integer model's laws are explicit assumptions recorded in assumption closure
whenever cited; adding a law follows
[admitting an arithmetic rule](foundation.md#admitting-an-arithmetic-rule).
Every variable ranges over `Int`; in division rows, `/` is the exact truncating
quotient of the named fixed carrier, declared once per carrier.

| Operation | Law | Statement |
| --- | --- | --- |
| Order | `EqualityToLessOrEqual`, `LessThanToLessOrEqual` | `left = right → left ≤ right`; `left < right → left ≤ right` |
| Order | the four transitivity laws | `first ≤ second → second ≤ third → first ≤ third`, and the same with `<` in either or both premises (a strict premise gives a strict conclusion) |
| Order | the four substitution laws | an equality substitutes either side of a `<` or `≤` |
| Order | `LessOrEqualAntisymmetry` | `left ≤ right → right ≤ left → left = right` |
| Order | `LessThanIrreflexive` | `value < value → ⊥` |
| Numerals | `DoubleZero`, `NegateZero` | `double(0) = 0`; `negate(0) = 0` |
| Numerals | `EvenBeforeOdd`, `OddBeforeNextEven`, `NegateOrder` | `double(value) < odd(value)`; `left < right → odd(left) < double(right)`; `left < right → negate(right) < negate(left)` |
| Addition | `Monotone`, `MonotoneBoth` | `left ≤ right → left + offset ≤ right + offset`; `first_low ≤ first_high → second_low ≤ second_high → first_low + second_low ≤ first_high + second_high` |
| Addition | `CancelSubtract` | `(minuend − subtrahend) + subtrahend = minuend` |
| Addition | `ZeroRight`, `ZeroLeft` | `value + 0 = value`; `0 + value = value` |
| Subtraction | `Zero`, `SelfZero` | `value − 0 = value`; `value − value = 0` |
| Subtraction | `Antitone`, `LessOrEqualAntitone` | `smaller < larger → minuend − larger < minuend − smaller`; `smaller ≤ larger → minuend − larger ≤ minuend − smaller` |
| Subtraction | `MonotoneAntitone` | `first_low ≤ first_high → second_low ≤ second_high → first_low − second_high ≤ first_high − second_low` |
| Subtraction | `CancelAddLeft`, `CancelAddRight` | `left + offset ≤ bound → left ≤ bound − offset`; `bound ≤ left + offset → bound − offset ≤ left` |
| Subtraction | `AddRightInverse`, `SubtractRightInverse` | `value + offset = total → value = total − offset`; `value − offset = difference → value = difference + offset` |
| Multiplication | `DistributeAdd` | `factor · (left + right) = factor · left + factor · right` |
| Multiplication | `MonotonePositive`, `AntitoneNegative` | `left ≤ right → 1 ≤ factor → left · factor ≤ right · factor`; `left ≤ right → factor ≤ −1 → right · factor ≤ left · factor` |
| Division | `DivideUpperPositive`, `DivideLowerPositive` | `0 ≤ dividend → 1 ≤ divisor → (dividend / divisor) · divisor ≤ dividend`; `dividend ≤ 0 → 1 ≤ divisor → dividend ≤ (dividend / divisor) · divisor` |
| Division | `DivideUpperNegative`, `DivideLowerNegative` | `0 ≤ dividend → divisor ≤ −1 → (dividend / divisor) · divisor ≤ dividend`; `dividend ≤ 0 → divisor ≤ −1 → dividend ≤ (dividend / divisor) · divisor` |
| Division | `QuotientUpperPositive`, `QuotientLowerPositive` | `1 ≤ divisor → bound · divisor ≤ dividend → bound ≤ dividend / divisor`; `1 ≤ divisor → dividend ≤ bound · divisor → dividend / divisor ≤ bound` |
| Division | `QuotientUpperNegative`, `QuotientLowerNegative` | `divisor ≤ −1 → dividend ≤ bound · divisor → bound ≤ dividend / divisor`; `divisor ≤ −1 → bound · divisor ≤ dividend → dividend / divisor ≤ bound` |
| Division | `DivisorCaseSplit` | every `divisor` satisfies one of `divisor ≤ −2`, `divisor = −1`, `divisor = 0`, `1 ≤ divisor` |
| Casts | `CastIdentity` | `cast(value) = value`, declared once per widening or exact cast between two named fixed carriers |
| Exact operations | `ExactOperationIdentity` | `operation(left, right) = math_operation(left, right)`, declared once per fixed-carrier exact division (and unsigned wrapping/saturating division), exact/wrapping/saturating remainder, or exact left shift (`left · 2^right`) |
| Integer comparison | `IntegerComparison` | For `left, right : Integer`, evidence that builtin `equals_Integer(left, right)` returns true gives `Id Integer left right`, and conversely. Each direction names the same computational integer type and operation. |
| Integer representation | `IntegerValueRoundTrip` | Reading the mathematical value of an integer represented in its original computational type returns that integer. Fixed-width types require both range bounds. Plain `u` requires nonnegativity, and every mathematical integer belongs to plain `i`. |

Each law in this table is an explicit assumption recorded in assumption closure
unless replaced by a derivation checked by the mathematical core.

The source compiler must verify positivity and preserve nominal identity and
stated propositions during translation; the kernel checks the declaration graph
it receives.

## Reference rule correspondence

Each row compares one rule from Gilbert et al. (POPL 2019, Fig. 1 p. 1:9 for
MLTT and §§3.2–3.6 pp. 1:9–1:12 for sMLTT) with the kernel's typing and
conversion rules. *Matches* means identical derivability in both directions;
*Restriction* means kernel derivations are a strict subset of reference
derivations; *Extension* means the kernel admits derivations not in the printed
rules (which need separate justification).

| Reference rule | Kernel rule | Correspondence |
| --- | --- | --- |
| Empty context; context extension by a type; variable; weakening (Fig. 1) | de Bruijn context extension with a sort-checked binding; `Variable(index)` looks up and shifts its binding | Matches. Weakening is admissible through shifting rather than a primitive rule. |
| `Type_level : Type_{level+1}` (Fig. 1); `sProp_level : Type_{level+1}` (§3.2) | `Type(level)` and `Strict(level)` both infer `Type (level+1)` | Matches, with universe-polymorphic levels and no `imax`. |
| Π formation `Type_max(first_level, second_level)` with relevant codomain (Fig. 1, §3.2) | `Pi` with a `Type` codomain sort forms `Type (max)` for either domain sort | Matches. |
| Π formation into `sProp_max(first_level, second_level)` when the codomain is strict (§3.2) | `Pi` with a `Strict` codomain sort forms `Strict (max)` | Matches the predicative variant; the impredicative variant is excluded. |
| Abstraction and application (Fig. 1) | `Lambda` checks its body against the codomain; `Apply` substitutes the argument | Matches. |
| Relevant Σ formation over two relevant components (Fig. 1) | `Sigma` forms `Type (max)` | Matches. |
| Strict `Σs` over two strict components (§3.6) | `Sigma` with both component sorts `Strict` forms `Strict (max)` | Matches. The paper's note that projections and surjective pairing need no added rules holds here: `Fst`/`Snd` and pair eta are the relevant ones. |
| Σ with one strict and one relevant component | `Sigma` forms `Type (max)` | Extension: neither Fig. 1 (both `Type`) nor §3.6 (both `sProp`) prints this rule. |
| Pair introduction (Fig. 1) | `Pair` against `Sigma` checks the second component at the codomain instantiated by the first | Matches the intended rule (the paper's Fig. 1 has a printing typo that puts the first-component binder into the second premise's context instead of substituting the first component into the codomain). |
| First and second projection (Fig. 1) | `Fst`, `Snd` | Matches. |
| Conversion rule (Fig. 1) | Type checking compares inferred and expected types with typed conversion | Matches. |
| β, projection computation, surjective pairing (Fig. 1) | β and π reductions; pair eta in both directions at a `Sigma` shared type | Matches. |
| Congruence for every constructor (§3.1 text: "congruence rules for every constructor"; Fig. 1 prints "(congruence rules omitted)") | Head-matched typed recursion for every former, introduction and stuck eliminator | Matches. |
| Definitional proof irrelevance at a strict type (§3.2) | Typed conversion accepts any two terms whose shared type has a `Strict` sort | Matches; the shared type decides, never the terms' shapes. |
| `sEmpty : sProp_level` at every level, no premise (§3.3) | `Empty` infers `Strict 0` only | Restriction: only the `level = 0` instance. Without cumulativity, `sEmpty` is not a `Strict 1` proposition. |
| `sEmpty_rect Target proof : Target` into any `Univ_level` (§3.3) | `EmptyEliminate` forms a target of either sort and checks the scrutinee against `Empty` | Matches. |
| Derived `sUnit := sEmpty → sEmpty` (§3.3) | Derived, with no former | Matches. |
| Squash formation from `Type_level` into `sProp_level`; `sq` (§3.4) | `Squash` requires a `Type` domain and forms `Strict` at its level; `SquashIntro` | Matches the primitive rule. The predicative encoding's `target_level < source_level` side condition belongs to the encoding, not to this primitive. |
| `unsq Target handler scrutinee : Target` with `Target : sProp_target_level` (§3.4) | `SquashEliminate` requires a strict target and `handler : Carrier → Target` | Matches; ι-unsq is the computation the irrelevance makes harmless. |
| Box formation from `sProp_level` into `Type_level`; `box` (§3.5; printed `Prop_level`, `sProp_level` meant) | `Box` requires a `Strict` domain and forms `Type` at its level; `BoxIntro` | Matches. |
| `unbox` with a motive into `Type_motive_level` or `sProp_motive_level`; `unbox Motive handler (box proof) ≡ handler proof` (§3.5) | `BoxEliminate` accepts a motive into either sort; ι-unbox | Matches. |

Beyond the reference figure, the kernel adds typed function eta, relevant
identity, `Two`, and native inductive blocks, justified in earlier sections.
Section 4's consistency proof translates sMLTT into extensional type theory
(Fig. 3, Lemma 4.1, Theorem 4.2), covering all matching and restricted rows; the
mixed-sort Σ extension requires separate justification beyond that translation.
Section 4.4's UIP extension stays excluded.

## Evidence requirements

Checked examples and rejection controls witness specific judgments; they prove
neither consistency nor absence of bad derivations, and kernel-built encodings
do not prove faithful source elaboration. Source carrier, binder, and capture
identities, positivity, recursive termination, and exact assumption dependencies
must be checked independently and preserved through receiving and execution. The
[foundation's acceptance examples](foundation.md#migration-acceptance) require
both source-level and kernel checks.

## Trust boundary and explicit non-claims

Trusted code is limited to the mathematical kernel proper: term representation,
capture-avoiding substitution, typing, typed conversion, signature checking, and
proof evidence verification (including batch import, exact syntax interning, and
reuse of already-checked ordered signatures). Batch checking imports into one
owned arena and rechecks every context and judgment under one shared budget;
local handles never imply cross-arena identity. Schemes, theorems, and bounded
denotation are untrusted *data* the kernel re-decides, so defects in them cause
rejections rather than unsound acceptances.

The strict layer consists of `sEmpty` (with ex falso into either sort),
`Squash`/`sq`/`unsq` (existence without witness extraction; dependent
elimination derives from irrelevance), `Box`/`box`/`unbox` (the converse
embedding, whose non-dependent strict-motive case is `Box Proposition → Proposition`), and derived
`sUnit := Π(_ : sEmpty). sEmpty`. Because the shared type's sort governs
definitional irrelevance, `Box`'s relevant payload keeps neutral proofs distinct
from canonical `box`. `Squash` in [mathematical bindings](mathematical_bindings.md)
maps to this kernel former.

**Explicit non-claims:** K/UIP, identity eta, `Two` eta, inductive eta, function
extensionality, equality reflection, cumulativity, `imax`, and impredicativity.
Conversion decides definitional equality only and is sound and
bounded-incomplete under the step ceiling. Normalization is argued at section-4
level, not mechanized. Assumption closure is computed over the stored signature;
whether to accept that closure is receiver policy outside the kernel.
