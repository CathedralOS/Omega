# Kernel metatheory

This document records the metatheory of the implemented proof kernel under the
[selected unified native inductive profile](inductive_profile.md#native-inductive-declarations).
Like section 4 of the reference paper, it argues directly over the rules the
checker implements—it is neither a mechanized proof nor an imported acceptance
verdict. Each claim states its status: *argued* (justified here), *witnessed*
(exercised by the named test), or *by construction* (enforced by the
implementation). Code anchors are relative to
`source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/`.

<a id="the-implemented-calculus"></a>

## Calculus and checking judgments

The checking judgments are:

| Judgment | Implementation | Meaning |
| --- | --- | --- |
| `Σ ⊢ ok` | `signature.rs::check_signature` | declaration `i` checks under prefix `0..i` |
| `Σ; Δ; Γ ⊢ t : T` | `typing.rs::infer_type` / `check_type` | typing under signature `Σ`, level arity `Δ`, and context `Γ` |
| `Σ; Δ; Γ ⊢ s ≡ t : T` | `conversion.rs::convertible` | typed conversion at shared type `T` |
| certificate `Σ; Δ; Γ ⊢ t : T` | `certificate.rs::verify_mathematical_certificate` | signature check, context formation, then `check_type` |
| assumption closure | `signature.rs::{assumption_closure, judgment_assumption_closure}` | exact transitive assumption set over stored statements and bodies |

Terms (`term.rs::Term`) cover `Variable`, `Sort` (`Type u` relevant / `Strict u`
irrelevant), `Pi`, `Lambda`, `Apply`, `Sigma`, `Pair`, `Fst`, `Snd`, `Two`,
`TwoZero`, `TwoOne`, `CaseTwo`, `Id`, `Refl`, `IdElim`, the strict layer
(`Empty`, `EmptyElim`, `Squash`, `SquashIntro`, `SquashElim`, `Box`, `BoxIntro`,
`BoxElim`), `Constant{declaration, levels}`, and the arena `Dummy` (never
well-typed). Universe levels are `Constant`, `Parameter(i)`, `Successor`, and
`Maximum`—no `imax`, matching the predicative core. Native inductive type
formers, constructors, and recursors are ordinary `Constant` references whose
`DeclarationKind` (`Inductive`, `Constructor`, `Recursor`) is validated as a
contiguous block by `inductive.rs::check_inductive_block`.

Weak-head reduction `t ⟶ t'` (`conversion.rs::weak_head_normalize`) charges one
budget step per rule along head spines only:

- δ: `c(ls) ⟶ body[ls]` for a definition constant `c`; assumptions, inductive
  type formers, and constructors stay neutral.
- β: `(λ.b) a ⟶ b[a]`.
- π: `fst ⟨u,v⟩ ⟶ u`; `snd ⟨u,v⟩ ⟶ v`.
- ι-Two: `caseTwo(C,d0,d1,zero) ⟶ d0`; `… one ⟶ d1`.
- ι-Id: `J(C,d,y,refl A x) ⟶ d`.
- ι-Ind: `I_m.rec(ls) params motives minors indices (C_c(ls') params fields) ⟶
  minor_c fields ihs` in one step (`inductive.rs::reduce_recursor`), where each
  recursive field `f` of type `Π(x:D). I_j params idxs` contributes induction
  hypothesis `λ(x:D). I_j.rec(ls) params motives minors idxs (f x)` (or
  `I_j.rec(ls) params motives minors idxs f` when `r = 0`).
- ι-unsq: `unsq P f (sq A a) ⟶ f a`; `sEmpty_rect` has no constructor to fire
  on.
- ι-unbox: `unbox P f (box A a) ⟶ f a`.

The public conversion entries (`convertible` and `convertible_retaining`) first
check that `T` is a type, then check `s : T` and `t : T`, sharing one context,
one inference cache, and the caller's single `Budget`. A malformed shared type
errors before operand checking, and an ill-typed operand always raises a typed
error—even when reduction, reflexivity, or strict irrelevance would otherwise
mask it. Internal typing continuations reuse their already-checked premises and
compare directly without re-entering the public judgment.

Like `infer_type` and `check_type`, public conversion requires a well-formed
context and signature (which the certificate route checks first, as described
under context validity below). It never accepts an unchecked context.

Once the shared type `T` is verified to be a type, conversion `s ≡ t : T` runs
in stages:

1. **Strict proof irrelevance:** if `T`'s sort is `Strict`, both sides convert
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
     `CaseTwo`/`IdElim`/`EmptyElim`/`SquashElim`/`BoxElim`, and stuck native
     recursor applications) compare at inferred types.
   - `Id`/`Refl`/`Squash`/`SquashIntro`/`Box`/`BoxIntro` compare at the shared
     type's structure.
   - Sorts compare via `levels_equal`; assumption, inductive, and constructor
     constants convert only for the same declaration with equal level
     instantiations.

`typing.rs::check_type` checks introduction forms against the expected head
constructor rather than comparing whole inferred types: `Pair` checks
componentwise against `Sigma` (instantiating the codomain with the first
component), and `Lambda` against `Pi` converts its annotation against the
expected domain and checks its body against the codomain in the extended
context. That `Lambda` rule lets a binder body check against a dependent `Sigma`
componentwise—without it, inference would produce a non-dependent pair type that
cannot convert to the tagged family.

## Structural properties

**Weakening.** If `Σ; Δ; Γ ⊢ t : T` and `Γ'` inserts a well-formed binding into
`Γ`, then `Σ; Δ; Γ' ⊢ ↑t : ↑T` under the induced shift. *Argued:* induction on
the derivation. Every rule reads variables through `Context::lookup`, which
shifts stored bindings by `index + 1` (`typing.rs`), while signature and level
arity do not depend on binders. `Context::extend` is the single-binder case.
`shift` (`substitution.rs`) performs this exact arithmetic: binders increment
the cutoff, and constants and level arguments stay fixed.

**Term substitution.** If `Σ; Δ; Γ, x:A, Γ' ⊢ s : S` and `Σ; Δ; Γ ⊢ a : A`,
then `Σ; Δ; Γ, Γ'[x:=a] ⊢ s[x:=a] : S[x:=a]`. *Argued:* induction on `s`'s
derivation. The variable case uses `lookup` plus weakening on `a`. Every other
case follows by congruence because `substitute_at` distributes over all formers
and shifts the argument by binder depth at each use—making variable capture
impossible by de Bruijn construction. This lemma discharges both β-preservation
and dependent-codomain instantiation in application checking
(`substitute(codomain, argument)`). *Witnessed:*
`substitution_shifts_free_variables_under_binders` and the capture-rejection
controls.

**Level substitution.** Any judgment checked at level arity `n` holds at every
well-formed instantiation of its parameters. *Argued:* induction on the
derivation. `instantiate_levels` rewrites only `Sort` payloads and `Constant`
level arguments, which typing rules only scope-check. A parametrically checked
declaration is therefore sound at every instantiation, justifying instantiated
`Constant` statements. *Witnessed:* `indexed_levels`' family at `[0]` and `[1]`
through one checked declaration.

**Context validity.** Every binding in a checked context is a type under its
prefix. *By construction* on the certificate route:
`verify_mathematical_certificate` calls `infer_sort` on each binding under the
prefix before extending, and `check_signature` checks each declaration closed
under its level arity so any free `Variable` fails with `UnboundVariable`.

## Preservation

If `Σ; Δ; Γ ⊢ t : T` and `t ⟶ t'`, then `Σ; Δ; Γ ⊢ t' : T`. *Argued* by cases on
the reduction step:

- δ: the definition's body checked at its statement under the signature prefix,
  and level substitution preserves typing of the instantiated body.
- β: inversion of application and lambda typing plus the substitution lemma.
- π: inversion of componentwise pair checking.
- ι-Two: each branch checked at `C zero` or `C one`, matching the eliminator's
  inferred type on that constructor.
- ι-Id: typing `J` already verified `endpoint ≡ recorded` (which for `refl A x`
  is `x`), so base `d : C x (refl A x)` has type `C y (refl A x)` up to
  conversion—the standard modulo-conversion shape for typed equality.
- ι-Ind: `inductive.rs::check_inductive_block` checks that each recursor's
  stored type converts to the kernel-computed eliminator type and that each
  constructor returns the target inductive at uniform parameters. When
  `I_m.rec(ls) params motives minors indices (C_c(ls') params fields)` reduces,
  `reduce_recursor` applies `minor_c` to `fields` and the recursive induction
  hypotheses, reaching `motive_m indices (C_c(ls') params fields)` by the
  substitution lemma.
- ι-unsq: the eliminator has type `P`, and `f a : P` by application because
  `f`'s domain converts to the squashed carrier and `a` checked at that carrier.
- ι-unbox: the eliminator has type `P x` for scrutinee `x`; when `x = box A a`,
  `f` of type `Π(a:A). P (box A a)` yields `f a : P (box A a)`.

*Witnessed:* computation tests exercise every ι rule with an arbitrary neutral
child function, and step-ceiling controls verify that exhausted reduction raises
a typed error rather than hanging.

## Normalization

Well-typed terms strongly normalize under `⟶`, so weak-head normalization—the
only reduction conversion runs—terminates on them. *Argued* at the level of the
reference paper's section 4:

- The base two-layer calculus (sorts, Π, Σ) is the predicative sMLTT fragment
  covered by the paper's reducibility argument; strict irrelevance acts in
  conversion, not reduction.
- `sEmpty`/`sEmpty_rect`, `Squash`/`sq`/`unsq`, `Box`/`box`/`unbox`: the strict
  redexes (`unsq P f (sq a) → f a` and `unbox P f (box a) → f a`) fire only on
  matching introductions as projection-shaped steps, while `sEmpty_rect` never
  fires because `sEmpty` has no constructors. Strict unit is derived
  (`sUnit := Π(_ : sEmpty). sEmpty`), adding no former.
- `Two`/`caseTwo`: reduction fires only on the two constructors; `Two`'s
  reducibility candidate consists of its two constants.
- `Id`/`J`: reduction fires only on `refl`; the candidate for `Id A x y`
  interprets proofs as `refl` (when `x ≡ y`) or neutrals—the standard model of
  intensional identity without K.
- Native inductive types (`inductive.rs`): `I_m.rec` fires only on a matching
  constructor `C_c` of its block and recurses only on strict subterms validated
  strictly positive by `check_inductive_block`, with predicativity enforced by
  `level_leq`. Strong normalization follows from the standard
  reducibility-candidate construction for strictly positive predicative
  inductive families (Lean 4 / Rocq).
- Typed function eta and strict collapse live in *conversion*, not reduction, so
  they cannot cause diverging reductions; the conversion termination argument
  below accounts for them.
- δ-unfolding terminates independently: prefix-checked signatures strictly
  decrease the greatest reachable declaration index on every unfold, forbidding
  recursive definitions.

*Justification:* argued at paper level, not mechanized, matching section 4 of
the reference paper. Soundness does not rely on normalization; normalization
makes conversion decidable in principle.

## Conversion is a decision procedure

**Termination.** On two terms checked at `T`, `convertible` terminates absent
the step ceiling. *Argued* by lexicographic measure on (structure of `T`'s
weak-head normal form, compared terms):

- Weak-head normalization terminates by the argument above.
- Strict collapse, sorts, nullary constructors, and mismatched heads return
  immediately.
- `Pi`/`Sigma` recursion descends into subterms of `T`.
- Lambda-lambda and both eta rules at `Π(x:A).B`/`Σ` recurse at `B` or a
  component, shrinking the *type* (which makes function eta terminate even
  though `f x` is larger than `f`; typedness is essential because only the
  shared type authorizes the descent, and a strict `Pi` already collapsed).
- Neutral-spine cases and their `infer_type` calls recurse on strict subterms at
  inferred types.

**Soundness.** Under a well-formed signature and context, `convertible`
returning `true` proves both operand typing judgments and implies `s ≡ t : T`
declaratively. *Argued:* every branch implements either a declarative rule
(strict irrelevance, congruence, pair eta, typed function eta, reflexivity) or
weak-head reduction plus transitivity. Returning `false` on mismatched canonical
heads is the complementary correctness check, not an equality claim.

**Completeness.** On well-typed inputs, every declaratively convertible pair is
accepted. *Argued:* the reduction rules are orthogonal—each left-hand side has a
distinct head pattern (`Apply`∘`Lambda`, projection∘`Pair`,
eliminator∘constructor, or definition constant) with no critical pairs—so
reduction is confluent and weak-head normalization yields a canonical head. The
comparison clauses exhaust all normal-form pairs at a shared type: distinct
canonical heads never convert (former injectivity follows from confluence and
having no rule equating formers), neutrals never convert to canonical forms, and
neutrals reduce to spine equality at inferred types. Eta triggers at the exact
`Pi`/`Sigma` shared types where declarative eta applies.

**Resource ceiling.** `Budget` makes conversion total on all inputs: exhaustion
returns `CoreError::StepCeiling` (a typed error, never `Ok(false)` or a hang).
Public conversion charges both operand checking and comparison to that single
ceiling without refreshing it. Under a well-formed signature and context, the
checker is therefore *sound and bounded-incomplete*: a valid conversion past the
ceiling is refused, never misdecided. `DEFAULT_CONVERSION_STEPS` is a policy
default outside the calculus. *Witnessed:*
`conversion_refuses_at_the_step_ceiling` and the computation ceiling controls.

Stack depth is handled outside the calculus as well. Because checkers and
bounded denotation recurse over term and proof structure,
`certificate.rs::run_on_verification_stack` executes public verification and
denotation on a dedicated 256 MiB worker stack (scoped thread, re-throwing
panics on the caller). Excessive depth fails cleanly as a typed error instead of
aborting the process, without altering the recursive algorithm or its
metatheory.

**Decidable level equality.** `levels_equal` compares `max`-normal forms
(constant floor plus per-parameter successor offsets with constant-floor
absorption). Two normal forms match exactly when they define the same function
over the naturals; because associativity, commutativity, idempotence of `max`,
distribution of `succ`, and floor absorption form the free algebra for this
signature, the decision is complete—no level solving, and distinct parameters
never convert. *By construction* and *witnessed* by
`the_level_algebra_decides_sort_conversion`.

## Declarations and exact assumption closure

`check_signature`'s prefix discipline enforces the declaration model: a
`Constant` can cite only strictly earlier declarations, so self- and
forward-references fail with `UnknownDeclaration`, recursive definitions cannot
exist, and δ-unfolding terminates by decreasing declaration index. *Witnessed:*
`check_signature_rejects_self_and_forward_references`,
`a_second_declaration_references_only_the_checked_prefix`, and
`a_definition_constant_unfolds_and_an_assumption_stays_neutral`.

Assumption closure is *exact* by construction: `collect_references` walks the
stored statement and body syntax of every reachable declaration and returns all
transitively reachable assumption indices—the [foundation](foundation.md)'s
"complete reachable checked declaration graph". Because it inspects stored
terms rather than post-conversion forms, a theorem whose statement names an
axiom-dependent definition keeps that assumption even if its proof never unfolds
the definition. *Witnessed:*
`assumption_closure_reaches_through_statements_and_bodies`,
`assumption_statements_carry_the_closure_too`, and wire test
`an_axiom_dependent_theorem_keeps_its_assumption_through_the_wire`. Whether a
receiver accepts that closure is policy outside the kernel.

## Native inductive declarations and scheme correspondence

Under the [unified native inductive profile](inductive_profile.md#native-inductive-declarations),
plain recursive data, ADTs, value-indexed families, and mutually recursive
blocks declare directly as contiguous `DeclarationKind` blocks
(`[I_0..I_{M-1}, C_0..C_{K-1}, I_0.rec..I_{M-1}.rec]`) validated by
`inductive.rs::check_inductive_block`:

- **Formation:** each `I_m` checks under the signature prefix and ends in a
  relevant `Sort::Type(u_m)`, sharing a uniform parameter prefix across the
  block.
- **Constructors:** each `C_c` checks with the block's inductive type formers in
  scope, enforcing universe predicativity (`level_leq` against `u_m`), strict
  positivity of all recursive occurrences, and a return type of
  `I_m params indices`.
- **Recursor:** each `I_m.rec` must match the kernel-computed dependent
  eliminator type (`build_recursor_type`), with motive in `Sort::Type(w)`
  (relevant only; strict targets route through `Box`).
- **Computation:** `I_m.rec(ls) params motives minors indices (C_c(ls') params
  fields) ⟶ minor_c fields ihs` reduces *definitionally* in one step via
  `reduce_recursor`, including for neutral arguments and ω-branching recursive
  fields. *Witnessed:* `inductive_profile` tests in `mathematical-kernel`, plus
  `indexed_vector`, `indexed_derivation`, `indexed_levels`, `indexed_mutual`,
  `indexed_nested`, and `indexed_relations` in `proof-admission`.

The [quotient](quotients.md#set-quotient-foundation) scheme keeps its admitted
and derived declarations separate: the seven interface axioms (`Q`, `project`,
`setQ`, `sound`, `effective`, `elim`, `beta`) are named assumptions with exact
statements, while `transport`, `idTrans`, `transportConst`, and `lift` are
checked definitions derived from them. Because `beta` is a relevant `Id` rather
than a conversion rule, a quotient's representative cannot be extracted. No
other quotient declaration is admitted—for example, a lift whose result also
depends on a premise about the class needs a function-valued motive and hence
function extensionality, which the calculus omits, so the kernel provides none.
*Witnessed:* the `quotient_*` scheme tests, including
`quotient_beta_is_propositional_evidence_not_conversion` and
`quotient_assumption_closure_records_the_admitted_interface`.

**Bounded-certificate denotation.** `denote_bounded_certificate` is an untrusted
elaborator: it emits a `MathematicalCertificate` that
`verify_mathematical_certificate` re-decides from scratch, reducing soundness to
the kernel's own judgment.
[The bounded denotation module](../../../source-rust/subsystems/compiler/psi/semantics/proofs/bounded/bounded_denotation/bounded_denotation.rs)
justifies meaning preservation per connective (atoms as `Type 0` assumptions,
scalar `Equal` as `Id` over its carrier, connectives as `Σ`/tagged sums/`Π`, and
decided non-reflexive primitives as named decision assumptions).

Every certificate rule family translates cleanly:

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
- **Binary numerals and discreteness.** Fixed scalar literal magnitudes use
  shared signed binary definitions over `zero`, `double`, `odd`, and `negate`
  (larger closed values keep opaque exact-value interning). Outward discreteness
  derives adjacent-literal order from five fixed laws plus mixed transitivity.
  Inward discreteness, open `a < b ⊢ a + 1 <= b`, `IntegerPowerOfTwoOrder`, and
  the four provisional float rules (`IeeeFloatOrderChain`,
  `FloatMeaningNormalization`, `FloatIntegerConversion`, `IntegerFloatExact`)
  map to rule-instance decisions because the core has no IEEE model or power of
  two to derive them from.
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
  difference collapsed to numeral `n`, an interned numeral-operation equation
  `add n r = e` replaces applicative `add (sub e r) r`. Correlated subtraction
  reuses this machinery with the two `add`/`sub` adjunctions
  `add a c ≤ b → a ≤ sub b c` and `b ≤ add a c → sub b c ≤ a`, reversing a
  closed sum's `add e r = n` equation where needed. No arithmetic law becomes
  definitional conversion, other open operations stay opaque, and recursive
  evaluator preflights may revisit prefixes (shallow storage does not guarantee
  linear checking cost).
- **Add/subtract definition and direct affine bounds.** Exact-add definition
  bounds combine operand bounds via `a ≤ b → c ≤ d → add a c ≤ add b d`,
  transport onto `out` via the cited `out = l + r` equality, and land on the
  literal endpoint via `add lb rb = k`. Each operand reshapes its evidence: `≤`
  stands, operand-to-literal `Equal` uses `eq_le` in either orientation, literal
  addends use `refl`, and `Truth` over an open addend uses an interned carrier
  membership assumption `IntLe min' op'` or `IntLe op' max'` (quantifying over
  all `Int` would be false). Unrepresentable bound literals keep the instance
  fallback. Direct `IntegerAffineBound` add projects both conjuncts from its `Σ`
  premise directly onto `add` (keeping the fallback if the endpoint sum
  overflows numerals); direct subtract flips the right operand's direction and
  applies `a ≤ b → d ≤ c → sub a c ≤ sub b d` plus `sub lb rb = k`, covering
  `(Exact, Carrier)` boundaries and negative bounds on unsigned carriers.
- **Rule-instance fallback.** Remaining families (other bound and
  correlated-root witnesses, transport through opaque operations, reversed
  identities inside connectives, and extra Boolean normalization) denote a
  *rule-instance decision*: an assumption constant
  `Π(_ : ⟦premise₁⟧). … . ⟦conclusion⟧` re-decided during denotation by the same
  shared function the bounded checker runs, applied to the denoted premises. The
  assumption closure then records the exact arithmetic or conversion step.
  Source invalidity, unsupported valid encodings, and producer defects stay
  distinct outcomes; exhausting the optional transport producer's construction
  allowance falls back to this explicit assumption-bearing route without
  claiming an unchecked derivation or breaking previously accepted evidence.

*Witnessed:* bounded-denotation unit tests check exact law closures and identity
compositions; `compiler/tests/kernel_discreteness.rs`,
`compiler/tests/kernel_subtract_order.rs`, `compiler/tests/kernel_add_bound.rs`,
and `compiler/tests/kernel_equality_transport.rs` independently reconstruct
obligations and equations from Terminal bytes (dropping source in the transport
test), verify kernel proofs and wire roundtrips, and check invalid controls
(non-decreasing ranks, insufficient guards, flipped guards, wrong addends,
missing equations, altered J endpoints, and negated results). Each receipt logs
exact closure, term storage, normalization budget, and wire size as per-test
measurements, not general speed claims. `terminal-codec` bounded-certificate
tests verify retained declarations, shared-integer closure, quantified order
laws, fixed-to-mathematical equality citations, and rejection of altered
endpoints, forged evidence, mismatched conclusions, and bad wire data.

### Assumed laws of the integer model

The integer model's laws are explicit assumptions—believed, not derived. Any
proof citing one records it in its assumption closure, and `source_safety_roster`
in `bounded_denotation.rs` returns the full declared set shared by bounded
certificates and source integer search for value-indexed data. Adding a law
follows the [rule for admitting an arithmetic rule](foundation.md#admitting-an-arithmetic-rule).
Every variable ranges over `Int`; in division rows, `/` is the exact truncating
quotient of the named fixed carrier, declared once per carrier.

| Operation | Law (code name) | Statement |
| --- | --- | --- |
| Order | `EqualityToLessOrEqual`, `LessThanToLessOrEqual` | `x = y → x ≤ y`; `x < y → x ≤ y` |
| Order | the four transitivity laws | `x ≤ y → y ≤ z → x ≤ z`, and the same with `<` in either or both premises (a strict premise gives a strict conclusion) |
| Order | the four substitution laws | an equality replaces either side of a `<` or `≤` |
| Order | `LessOrEqualAntisymmetry` | `a ≤ b → b ≤ a → a = b` |
| Order | `LessThanIrreflexive` | `x < x → ⊥` |
| Numerals | `DoubleZero`, `NegateZero` | `double(0) = 0`; `negate(0) = 0` |
| Numerals | `EvenBeforeOdd`, `OddBeforeNextEven`, `NegateOrder` | `double(x) < odd(x)`; `x < y → odd(x) < double(y)`; `x < y → negate(y) < negate(x)` |
| Addition | `Monotone`, `MonotoneBoth` | `a ≤ b → a + c ≤ b + c`; `a ≤ b → c ≤ d → a + c ≤ b + d` |
| Addition | `CancelSubtract` | `(b − c) + c = b` |
| Addition | `ZeroRight`, `ZeroLeft` | `a + 0 = a`; `0 + a = a` |
| Subtraction | `Zero`, `SelfZero` | `x − 0 = x`; `x − x = 0` |
| Subtraction | `Antitone`, `LessOrEqualAntitone` | `a < b → x − b < x − a`; `a ≤ b → x − b ≤ x − a` |
| Subtraction | `MonotoneAntitone` | `a ≤ b → d ≤ c → a − c ≤ b − d` |
| Subtraction | `CancelAddLeft`, `CancelAddRight` | `a + c ≤ b → a ≤ b − c`; `b ≤ a + c → b − c ≤ a` |
| Subtraction | `AddRightInverse`, `SubtractRightInverse` | `a + k = m → a = m − k`; `a − k = m → a = m + k` |
| Multiplication | `DistributeAdd` | `s · (a + b) = s · a + s · b` |
| Multiplication | `MonotonePositive`, `AntitoneNegative` | `a ≤ b → 1 ≤ r → a · r ≤ b · r`; `a ≤ b → r ≤ −1 → b · r ≤ a · r` |
| Division | `DivideUpperPositive`, `DivideLowerPositive` | `0 ≤ n → 1 ≤ d → (n / d) · d ≤ n`; `n ≤ 0 → 1 ≤ d → n ≤ (n / d) · d` |
| Division | `DivideUpperNegative`, `DivideLowerNegative` | `0 ≤ n → d ≤ −1 → (n / d) · d ≤ n`; `n ≤ 0 → d ≤ −1 → n ≤ (n / d) · d` |
| Division | `QuotientUpperPositive`, `QuotientLowerPositive` | `1 ≤ k → a · k ≤ m → a ≤ m / k`; `1 ≤ k → m ≤ a · k → m / k ≤ a` |
| Division | `QuotientUpperNegative`, `QuotientLowerNegative` | `k ≤ −1 → m ≤ a · k → a ≤ m / k`; `k ≤ −1 → a · k ≤ m → m / k ≤ a` |
| Division | `DivisorCaseSplit` | every `d` satisfies one of `d ≤ −2`, `d = −1`, `d = 0`, `1 ≤ d` |
| Casts | `CastIdentity` | `cast(x) = x`, declared once per widening or exact cast between two named fixed carriers |
| Integer comparison | `IntegerComparison` | For `x, y : T`, evidence that builtin `equals_T(x,y)` returns true gives `Id T x y`, and conversely. Each direction names the same computational integer type and operation. |
| Integer representation | `IntegerValueRoundTrip` | Reading the mathematical value of an integer represented in its original computational type returns that integer. Fixed-width types require both range bounds. Plain `u` requires nonnegativity, and every mathematical integer belongs to plain `i`. |

Three laws entered for value-indexed data—`DistributeAdd` (PR #5554) and
`ZeroRight`/`ZeroLeft` (PR #5587)—each motivated by a concrete program
(`vector_bound`'s induction step rewriting `10 * (previous + 1)` to
`10 * previous + 10`, and a tree rank check bounding `left + right + 1` below by
`left + 1`). They landed alongside the changes that needed them rather than in
separate per-law PRs as the admission rule requests.

`bounded_denotation/tests/law_arithmetic.rs` tests every law in this table
against computed arithmetic by declaring each law through the proof builder and
evaluating the actual kernel statement—not prose—in the standard integer model
(`+`, `−`, `·`, `double(x) = 2x`, `odd(x) = 2x + 1`, `negate(x) = −x`,
truncating `/` quotient, and identity casts). Every law holds over all
assignments in −8..=8; division laws also hold exhaustively on 4-bit carriers
(and two-variable laws on 8-bit carriers) using each carrier's exact division;
cast laws hold exhaustively on their source carriers. Adding a `CoreLaw` variant
without listing it in the test fails compilation.

Every law also pairs with a false twin the model must refute: replacing each
premise in turn with truth makes the weakened law fail (or divide by zero),
proving every side condition is necessary; premiseless laws use near misses
(such as `a + 1 = a` beside `ZeroRight`, or `DivisorCaseSplit` missing `d = 0`).
This confirms that standard integer arithmetic models every law on tested
inputs, not that the laws are derived—each row remains provisional until the
core checks its proof.

The source compiler must verify positivity and preserve nominal identity and
stated propositions during translation; the kernel checks the declaration graph
it receives.

## Reference rule correspondence

Each row compares one rule from Gilbert et al. (POPL 2019, Fig. 1 p. 1:9 for
MLTT and §§3.2–3.6 pp. 1:9–1:12 for sMLTT) with its kernel implementation in
`typing.rs`, `typing/judgments/judgments.rs`, and `conversion.rs`. *Matches*
means identical derivability in both directions; *Restriction* means kernel
derivations are a strict subset of reference derivations; *Extension* means the
kernel admits derivations not in the printed rules (which need separate
justification and are not automatically ratified).

| Reference rule | Kernel rule | Correspondence |
| --- | --- | --- |
| Empty context; context extension by a type; variable; weakening (Fig. 1) | de Bruijn `Context::extend` with a sort-checked binding; `Variable(i)` looks up and shifts its binding | Matches. Weakening is admissible through shifting rather than a primitive rule. |
| `Type_i : Type_{i+1}` (Fig. 1); `sProp_i : Type_{i+1}` (§3.2) | `Sort::Type(u)` and `Sort::Strict(u)` both infer `Type (u+1)` | Matches, with universe-polymorphic levels and no `imax`. |
| Π formation `Type_max(i,j)` with relevant codomain (Fig. 1, §3.2) | `Formation::Pi` with a `Type` codomain sort forms `Type (max)` for either domain sort | Matches. |
| Π formation into `sProp_max(i,j)` when the codomain is strict (§3.2) | `Formation::Pi` with a `Strict` codomain sort forms `Strict (max)` | Matches the predicative variant; the impredicative variant is not selected. |
| Abstraction and application (Fig. 1) | `Lambda` checks its body against the codomain; `Apply` substitutes the argument | Matches. |
| Relevant Σ formation over two relevant components (Fig. 1) | `Formation::Sigma` forms `Type (max)` | Matches. |
| Strict `Σs` over two strict components (§3.6) | `Formation::Sigma` with both component sorts `Strict` forms `Strict (max)` | Matches. The paper's note that projections and surjective pairing need no added rules holds here: `Fst`/`Snd` and pair eta are the relevant ones. |
| Σ with one strict and one relevant component | `Formation::Sigma` forms `Type (max)` (`dependent_pair_type_tracks_component_sorts`, `a_sigma_is_strict_only_when_both_components_are_strict`) | Extension: neither Fig. 1 (both `Type`) nor §3.6 (both `sProp`) prints this rule. |
| Pair introduction (Fig. 1) | `Pair` against `Sigma` checks the second component at the codomain instantiated by the first | Matches the intended rule. The printed premise `Γ, x:A ⊢ M : B` is a typo for `Γ ⊢ N : B{x := M}`. |
| First and second projection (Fig. 1) | `Fst`, `Snd` | Matches. |
| Conversion rule (Fig. 1) | `check_type` compares inferred and expected types with `convertible` | Matches. |
| β, projection computation, surjective pairing (Fig. 1) | β and π reductions; pair eta in both directions at a `Sigma` shared type | Matches. |
| Congruence for every constructor (§3.1 text: "congruence rules for every constructor"; Fig. 1 prints "(congruence rules omitted)") | Head-matched typed recursion for every former, introduction and stuck eliminator | Matches. |
| Definitional proof irrelevance at a strict type (§3.2) | `convertible` accepts any two terms whose shared type has a `Strict` sort | Matches; the shared type decides, never the terms' shapes. |
| `sEmpty : sProp_i` at every level, no premise (§3.3) | `Empty` infers `Strict 0` only (`empty_proposition_is_typed_only_at_strict_level_zero`) | Restriction: only the `i = 0` instance. Without cumulativity, `sEmpty` is not a `Strict 1` proposition. |
| `sEmpty_rect A e : A` into any `Univ_i` (§3.3) | `EmptyElim` forms a target of either sort and checks the scrutinee against `Empty` | Matches. |
| Derived `sUnit := sEmpty → sEmpty` (§3.3) | Derived, with no former | Matches. |
| Squash formation from `Type_i` into `sProp_i`; `sq` (§3.4) | `Squash` requires a `Type` domain and forms `Strict` at its level; `SquashIntro` | Matches the primitive rule. The predicative encoding's `j < i` side condition belongs to the encoding, not to this primitive. |
| `unsq P f x : P` with `P : sProp_j` (§3.4) | `SquashElim` requires a strict target and `f : A → P` | Matches; ι-unsq is the computation the irrelevance makes harmless. |
| Box formation from `sProp_i` into `Type_i`; `box` (§3.5; printed `Prop_i`, `sProp_i` meant) | `Box` requires a `Strict` domain and forms `Type` at its level; `BoxIntro` | Matches. |
| `unbox` with a motive into `Type_j` or `sProp_j`; `unbox P f (box a) ≡ f a` (§3.5) | `BoxElim` accepts a motive into either sort; ι-unbox | Matches. |

Beyond the reference figure, the kernel adds typed function eta, relevant
identity, `Two`, and native inductive blocks, justified in earlier sections.
Section 4's consistency proof translates sMLTT into extensional type theory
(Fig. 3, Lemma 4.1, Theorem 4.2), covering all matching and restricted rows but
not the mixed-sort Σ extension until that rule is selected and justified.
Section 4.4's UIP extension stays excluded.

<a id="evidence-ledger"></a>

## Evidence requirements

Checked examples and rejection controls witness specific judgments; they prove
neither consistency nor absence of bad derivations, and kernel-built encodings
do not prove faithful source elaboration. Source carrier, binder, and capture
identities, positivity, recursive termination, and exact assumption dependencies
must be checked independently and preserved through receiving and execution. The
[foundation's acceptance examples](foundation.md#migration-acceptance) require
both source-level and kernel checks.

## Trust boundary and explicit non-claims

Trusted code is limited to the kernel proper: `term.rs`, `substitution.rs`,
`typing.rs`, `conversion.rs`, `signature.rs`, `certificate.rs`, and
`certificate/batch.rs`—including the batch importer, exact syntax interner, and
reuse of already-checked ordered signatures. Batch checking imports into one
owned arena and rechecks every context and judgment under one shared budget;
numeric handles never imply cross-arena identity. Schemes, theorems, and bounded
denotation are untrusted *data* the kernel re-decides, so bugs in them cause
rejections rather than unsound acceptances.

The strict layer consists of `sEmpty` (with ex falso into either sort),
`Squash`/`sq`/`unsq` (existence without witness extraction; dependent
elimination derives from irrelevance), `Box`/`box`/`unbox` (the converse
embedding, whose non-dependent strict-motive case is `Box A → A`), and derived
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
