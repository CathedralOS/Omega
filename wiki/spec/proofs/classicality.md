# Classicality of the proof rules

Every proof rule an accepted proof evidence record can cite must respect the boundary
between constructive and classical reasoning: classical reasoning must never
enter the foundation silently or disguised as a translation.

Each proof evidence rule is classified into one foundation category. No admitted
rule may map to **Classical**, and only `SemanticAxiom` maps to **Trusted
admission**. Classification is a boundary requirement, not a soundness proof;
each rule's conversion algorithm, premise handling, and trusted admission
requires its own soundness justification.

## Foundations

- **Constructive** — intuitionistically valid inference; the conclusion follows
  constructively from checked premises.
- **Constructive-decidable** — constructive only because the checked relation is
  decidable on its carrier (closed integer relations, carrier bounds,
  discreteness of fixed integers, bounded denotation, checked witness
  conversion). Deciding a decidable relation is not excluded middle, but
  extending such a rule to an undecidable domain introduces a disguised
  classical step and requires reclassification.
- **Trusted admission** — not an inference rule; cites a verifier-reconstructed
  premise that enters as trusted input.
- **Classical** — reserved for excluded middle, double-negation elimination,
  proof by contradiction, choice, or deciding an undecidable relation. No
  admitted rule maps here.

## Proof evidence rules

| Rule | Foundation | Note |
| ---- | ---------- | ---- |
| `Primitive` | Constructive-decidable | Re-decides Truth, reflexive equality, integer relations, IEEE float literal relations, float-to-integer conversion eligibility, and carrier bounds. `ClosedIntegerRelation` evaluates closed relations, accepts open fixed-integer or mathematical relations whose sides differ by a constant after ring normalization (such as `value < value + 1`), and accepts fixed-integer equalities whose sides agree modulo `2^width` after wrapping normalization. It checks [pointwise bitwise equalities and order comparisons](../terminal-psi/integer_proof_evidence.md#bounded-bitwise-comparisons) over all possible bits of same-carrier operands, and [guarded wrapping comparisons](../terminal-psi/integer_proof_evidence.md#guarded-comparisons-of-wrapping-sums-and-differences) by enumerating reachable carry, borrow, and order states. Exact add, subtract, multiply, shift-left, and total widening read as their mathematical results: under [total arithmetic](contracts.md#total-arithmetic), such a term exists only after discharging representability, so `value < value +! 1` over `u8` holds wherever `value +! 1` can be formed. Closed IEEE float relations decide exact same-format literal leaves under IEEE semantics without inferring reflexivity for unknown values, and closed float-to-integer conversion checks distinguish undefined conversions from evaluation failure. [Integer proof evidence records](../terminal-psi/integer_proof_evidence.md#elementary-proof-evidence-rules) lists `IntegerCarrierBound`. The mathematical core derives closed relations and records open ones as assumed decisions of this judgment. |
| `SemanticAxiom` | Trusted admission | Cites one verifier-reconstructed axiom proposition; recorded on the acceptance. |
| `Assumption` | Constructive | Cites a scoped premise from the ambient or discharged-local premise roster. |
| `ConjunctionIntroduction`, `ConjunctionElimination` | Constructive | Standard ∧-I and ∧-E over checked conjunct children. |
| `DisjunctionIntroduction`, `DisjunctionElimination` | Constructive | ∨-I injects a proved disjunct; ∨-E checks each case branch under its locally pushed disjunct assumption. |
| `ImplicationIntroduction`, `ImplicationElimination` | Constructive | →-I discharges exactly the pushed premise on exit; →-E applies modus ponens to a checked implication. |
| `EqualitySymmetry`, `EqualityTransitivity` | Constructive | Symmetry and exact-shared-middle composition of proved equalities. |
| `PredicateDenotation` | Constructive-decidable | Definitional conversion through bounded predicate denotation; both sides re-denote to one goal. |
| `ValueEqualityTransport` | Constructive | Substitution along independently proved value equations (the J-rule shape); ambient premises stay unchanged. |
| `IntegerOrderWeakening` | Constructive | Definitional weakening: `left = right` or `left < right` entails `left ≤ right`. |
| `IntegerOrderDiscreteness` | Constructive-decidable | Literal adjacency from `value ≤ bound` to `value < bound + 1` (outward) and `value < bound` to `value ≤ bound − 1` (inward), plus open `left < right` to mathematical `left + 1 ≤ right`; sound because integer order is discrete and decidable. All three forms derive directly inside the mathematical core from the checked inductive integer theory. |
| `IntegerSubtractOrder` | Constructive-decidable | `difference = minuend − subtrahend ∧ 0 < subtrahend ⊢ difference < minuend` over exact fixed integers. |
| `IntegerAddOrder` | Constructive-decidable | `sum = left + right ∧ 0 < right ⊢ left < sum` over exact fixed integers. |
| `IntegerSubtractAntitone` | Constructive-decidable | `smaller_difference = minuend − larger ∧ larger_difference = minuend − smaller ∧ smaller < larger ⊢ smaller_difference < larger_difference` over exact fixed integers with one minuend. For unsigned fixed integers, compares a saturating difference against another saturating difference, a formed exact difference, or a plain value (its difference from zero). Ordered minuends and oppositely ordered subtrahends give nonstrict order; strict order needs one strict operand comparison and a positive larger difference. |
| `IntegerMathOrderTranslation` | Constructive | `left <= right` implies `left + offset <= right + offset` over mathematical integers, derived from addition monotonicity. Adds no new assumption or finite operation. |
| `IntegerOrderAntisymmetry` | Constructive | Opposite nonstrict integer bounds prove equality from order antisymmetry. Adds no excluded middle or new assumption. |
| `IntegerLessOrEqualTransitivity`, `IntegerStrictOrderTransitivity` | Constructive | Order composition with an exact shared middle; strict chains require at least one strict edge. |
| `IeeeFloatOrderChain` | Constructive-decidable | Composes a nonempty chain of checked IEEE `<`, `<=` and `==` premises at exact same-format middle terms, keeping each premise's assumption and semantic-axiom closure. A strict conclusion requires a strict premise, an `==` conclusion requires only `==` premises (read in either direction), and NaN-inclusive complements give no edge. |
| `FloatMeaningNormalization` | Constructive-decidable | Composes checked same-format meaning equations by congruence and evaluates closed catalog applications, keeping full dependency closure. Cancels binary32 → binary64 → binary32 only when the inner meaning has a binary32 projection or literal witness. Binary64 includes every binary32 finite value (precision 53 ≥ 24, max exponent 1023 ≥ 127, min subnormal exponent −1074 ≤ −149), and both formats preserve signed zeros, infinities, and semantic NaN. Adds no IEEE equality or raw-bit identity. |
| `FloatIntegerConversion` | Constructive-decidable | Transports an exact-integer eligibility goal or IEEE converter condition along a checked same-format IEEE equality to a finite nonzero literal, when a separate checked child proves the substituted goal. Alternatively, checked eligibility for the same source and integer destination entails the converter's canonical finite/toward-zero range conditions. Eligibility requires a finite integral value in exact integer range and excludes negative zero; successful truncation alone proves none of this. Every child keeps its dependencies. |
| `IntegerFloatExact` | Constructive-decidable | Proves that a live integer is exactly representable in binary32 or binary64. Zero maps to positive zero. For nonzero magnitude, bit length minus trailing zero bits must fit precision (24 or 53) and top exponent must fit the format. An unsigned `width`-bit carrier embeds when `width` fits precision; a signed carrier embeds when `width − 1` fits precision (including its minimum negative endpoint), provided the carrier exponent fits. Checked integer equality transport may substitute a known integer; a rounded conversion never proves exactness. |
| `IntegerOrderSubstitution` | Constructive | Replaces one endpoint through a proved equality; never changes strictness. |
| `IntegerAffineBound`, `IntegerExactAddDefinitionBound`, `IntegerExactSubtractDefinitionBound`, `IntegerCastBound`, `IntegerCorrelatedForbiddenRoots` | Constructive-decidable | Checked witness conversion over the decidable fixed-integer fragment. Each accepted use records the witness's semantic-axiom roster, keeping trusted admissions explicit as premises. |
| `IntegerRemainderWithinDividend` | Constructive-decidable | The `IntegerAffineBound` form for an exact remainder by a non-literal divisor: `min(dividend, 0) ≤ dividend % divisor ≤ max(dividend, 0)` once `0 < divisor` or `divisor < −1` is proved; cites its result equation like the other bound rules. |
| `IntegerQuotientAtMostDividend` | Constructive-decidable | The `IntegerAffineBound` form for an exact quotient by a value divisor: `dividend / divisor ≤ dividend` once `lower ≤ dividend` (for literal `lower ≥ 0`) and `0 < divisor` are proved; strict `dividend / divisor < dividend` requires `0 < dividend` and `1 < divisor`. Cites the exact quotient equation. |
| `IntegerBitwiseLiteralWithinPrefix` | Constructive-decidable | The `IntegerAffineBound` form for one bitwise AND or OR with a nonnegative literal over an operand proved in `lower..=upper` with `0 ≤ lower ≤ upper`. With `shared_prefix` the bits `lower` and `upper` share above their highest differing bit and `low_mask` the mask below it: `shared_prefix & mask ≤ value & mask ≤ (shared_prefix & mask) \| (mask & low_mask)` and `max(lower, shared_prefix \| constant) ≤ value \| constant ≤ shared_prefix \| constant \| low_mask`. Trusted directly by the kernel under [arithmetic rule admission](foundation.md#admitting-an-arithmetic-rule), and cites its result equation. |
| `IntegerMultipleRemainder` | Constructive-decidable | The `IntegerAffineBound` form for an exact remainder by a nonzero literal divisor (excluding signed `−1`) whose dividend expands over exact add, subtract, multiply, widen, and exact cast into a polynomial where every term either has a coefficient divisible by the divisor or carries an independently checked zero-remainder premise (`term % divisor == 0`) for that same carrier and divisor: `0 ≤ dividend % divisor ≤ 0`. Inline partial operations owe destination-carrier bounds, and all cited operation axioms and zero-remainder premises enter premise closure. |
| `IntegerPowerOfTwoOrder` | Constructive-decidable | `lower_exponent ≤ upper_exponent ⊢ 2^lower_exponent ≤ 2^upper_exponent` over mathematical integers, with each power written `1 << exponent`. Takes one nonstrict order premise (mathematical or lifted fixed-integer) with a nonnegative integer literal low exponent; the conclusion must match the two powers in the same order. Rejects a strict premise, open or negative low exponent, reversed conclusion, or mismatched exponent. |
| `IntegerMultiplyOrder` | Constructive | From mathematical `0 ≤ factor` and `left ≤ right`, conclude `factor * left ≤ factor * right` (or the mirrored form `left * factor ≤ right * factor`). Works over mathematical integers without altering finite carrier bounds or granting overflow authority; rejects unproved factor nonnegativity, strict or reversed premises, mismatched factors, or unproved operands. |
| `StructuralCaseExhaustion` | Constructive | Proves `subject in Case_1 \|\| subject in Case_2 \|\| ...` (listing each case of a sum declaration once) for a theorem's sum input where the declaration is bound. Derived by structural induction over the sum declaration (the motive is the disjunction of case tests, and each branch reduces its own test to `0 = 0`) rather than taken as an axiom. |
| `IntegerMathRemainderZero` | Constructive-decidable | Proves `dividend % divisor == 0` (or `0 == dividend % divisor`) in unbounded mathematical `Int` from up to two equality-substitution and factor-divisibility premises (including divisor refinement `d_prem % divisor == 0`), supporting `address` as well as fixed-width integer carriers. |

## Structural boundary

- **Definable negation.** `not Claim` means `Claim -> Falsehood`, so the proposition
  grammar can state excluded middle (`Claim OR (Claim -> Falsehood)`) and
  double-negation elimination (`((Claim -> Falsehood) -> Falsehood) -> Claim`). Writing
  these principles does not derive them: they are not licensed for arbitrary
  propositions without supporting premises. Decidable instances can still have
  constructive proofs, and any supplied classical premise stays an explicit
  dependency.
- **Contradiction elimination (`ex falso`).** Constructive: a checked proof of
  `Falsehood` establishes any well-formed goal under the same premises, for
  example via predicate-denotation conversion and conjunction elimination. See
  [contradiction elimination](#contradiction-elimination).
- **Recursion admission.** Constructive well-founded induction: a named ranking
  relation, a proved well-foundedness obligation, and a per-edge decrease
  proof evidence.
- **Mathematical core.** Predicative Π/Σ calculus with stratified relevant and
  strict universes—no cumulativity, no self-typing universe, predicative formation
  only. Its checked theorems (such as identity transport via `J`) are re-decided
  definitions, not axioms.

## Contradiction elimination

A proved contradiction shows that no execution satisfies a path's premises. For
example, an entry requirement `count >= 10` and a branch condition `count < 5`
cannot both hold for the same value, so obligations on that branch may close by
contradiction elimination. This is ordinary constructive reasoning, not
classical proof by contradiction or an unchecked escape.

The checker must verify the contradiction from valid premises about the exact
values and storage versions in scope. Failed proof search never proves
falsehood. Local branch assumptions and their conclusions cannot escape their
scope or justify another reachable path; joins keep all ordinary predecessor
obligations. Contradiction elimination never waives well-formedness, operand
formation, ownership, or authority rules.

The language permits contradiction elimination without fixing one encoding. One
derivation converts a checked `Falsehood` to `Falsehood AND goal` through their
equal bounded predicate denotations, then eliminates the conjunction. Both the
contradiction and all its premise dependencies stay checkable. Adding a
dedicated elimination rule would require the standard rule audit, not a shift
from constructive to classical logic.

Proving a path impossible, pruning its instructions, and warning about
unreachable source are separate decisions. A valid proof requires neither code
pruning nor a warning; see
[unreachable branches](../language/state_contracts.md#unreachable-branches) for
diagnostic policy.

## Trusted admissions outside the rule set

These are trusted premises or extensions rather than inference rules; the
checker records each on its acceptance for audit:

- `SemanticAxiom` citations (above) — verifier-reconstructed propositions.
- `EvidenceRoute::Admitted` — `ForeignBoundaryGuarantee`, `ProviderFact`, and
  `CheckedAssemblyClaim`: host/provider claims admitted under an
  installation-profile decision.
- The set-quotient interface — seven explicitly admitted named mathematical
  assumptions (`Quotient`, `project`, `setQuotient`, `sound`, `effective`, `elim`, `beta`) per
  the [quotient specification](quotients.md), with the rest derived by checked
  terms. Set-quotients fit a constructive foundation, but enter as named
  admissions and stay visible as such.

## Boundary statement

Acceptance requires a checked derivation under the exact recorded premises. A
classical formula may appear as a goal or premise without changing the grammar,
but citing it neither makes its conclusion an unconditional theorem nor makes
the assumption constructive.

Every inference rule requires a constructive justification, including any
decidability assumptions. Exhaustive classification exposes new rule variants to
review, but cannot catch defects in an existing rule, conversion algorithm, or
trusted admission. The combined calculus and its interpretation require the
justification specified in the [foundation](foundation.md) and
[kernel metatheory](kernel_metatheory.md).

## Obligation formation and proof search

Collecting a contract site or forming an obligation only states what must be
proved; neither produces a derivation. Proof-search helpers generate candidate
evidence for the classified rules above. The checker must never treat a reported
site, helper label, or failed search as an accepted fact. Boundary premises
still require the explicit admissions listed above.

## Verifier semantic-axiom reconstruction inventory

Every reconstructed fact that `SemanticAxiom` may cite falls into one of the
following exhaustive categories, distinguishing explicitly trusted
reconstructions from proof-gated derivations:

| Inventory member(s) | Foundation | Note |
| ------------------- | ---------- | ---- |
| `owner:{scalar-block-invariant, operation, call-requires, nominal-cleanup-requires, contract-ensures}` | Trusted admission | Decides *which* obligations exist; produces derivable obligation propositions to discharge, not inferences. |
| `terminator:{jump, conditional, structural-case, return, return-unit, return-unit-partial-affine, return-unit-nominal-affine, return-structural, crash}` | Trusted admission | Edge/exit axiom transport and per-clause obligation reconstruction; exit sets carry incoming axioms verbatim. |
| `fact:semantic-axiom-roster` | Trusted admission | Ordered, deduplicated proposition set cited by `SemanticAxiom` indices; dominance-order traversal decides membership, not equality. |
| `fact:goal-free-scalar-result`, `fact:scalar-carrier-bounds`, `fact:integer-structural-field-read-range`, `fact:field-store-leaf-equation`, `fact:structural-case-arm` | Trusted admission | Emits result-equality, carrier-bound, and establishment propositions into the axiom roster. |
| `fact:call-{parameter-instantiation, requires-instantiation, ensures-import}`, `fact:content-partition-composition`, `fact:successor-parameter-binding` | Trusted admission | Call-frame premise transport: adds parameter-binding equations and rewritten ensures/requires to the axiom set by reconstruction authority. |
| `fact:boolean-polarity-implications`, `fact:successor-path-transport`, `fact:branch-condition-transport`, `fact:header-invariant-members` | Constructive (proof-gated) | Every emitted fact must carry its own canonical proof evidence accepted by the proof checker before joining a premise roster—a re-decided derivation, not a trusted premise. |
| Licensed premise introductions inside `successor-path-transport` and `branch-condition` | Trusted admission | Explicitly enumerated residues admitted on the row: unrejected fixed-shape restatement, literal-adjacency disequality strengthening, equal-terms unsatisfiable arm falsehood, and backward-only boundary truth. |
| `fact:borrowed-storage-restoration-debt`, `fact:crash-site-retention`, `fact:proof-bearing-scalar-goal`, `fact:record-establishment`, `fact:scalar-case-establishment`, `fact:byte-extent-length`, `fact:structural-effect-observation`, `fact:return-result-binding` | Trusted admission | Reconstructed debt, retention, goal, and establishment propositions; the canonical-goal row fixes which proposition a producer may choose. |

Proof-gated rows require checked derivations from the classified rules and
keep their premise dependencies. Trusted rows record their admissions. Listing
these routes exposes the trust boundary for review, but exhaustiveness alone
does not prove that reconstruction or rule implementations honor the boundary.
