# Classicality audit of the proof rules

This document audits every proof rule an accepted certificate can cite against
the classical/constructive boundary required by the
[matching-logic exploration](../../drafts/reference/matching_logic.md):
classical reasoning must never enter the foundation silently or disguised as a
translation.

[AcceptedProofRule::foundation](../../../source-rust/subsystems/compiler/psi/semantics/proofs/bounded/proof/classicality.rs)
assigns each rule a `ProofRuleFoundation` through an exhaustive match, so a new
certificate rule will not compile until classified. Tests pin two invariants: no
rule maps to `Classical`, and only `SemanticAxiom` maps to `TrustedAdmission`.
This audit is a review inventory, not a soundness proof; each rule's
implementation, conversion algorithm, premise handling, and trusted admission
needs its own soundness justification.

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

## Certificate rules (`terminal_psi::ProofRule` → `AcceptedProofRule`)

| Rule | Foundation | Note |
| ---- | ---------- | ---- |
| `Primitive` | Constructive-decidable | `PrimitiveJudgment` re-decides Truth, reflexive equality, integer relations, and carrier bounds (`kernel.rs`). `ClosedIntegerRelation` evaluates closed relations, accepts open fixed-integer or mathematical relations whose sides differ by a constant after ring normalization (such as `x < x + 1`), and accepts fixed-integer equalities whose sides agree modulo `2^width` after wrapping normalization. It checks [pointwise bitwise equalities and order comparisons](../terminal-psi/integer_certificates.md#bounded-bitwise-comparisons) over all possible bits of same-carrier operands, and [guarded wrapping comparisons](../terminal-psi/integer_certificates.md#guarded-comparisons-of-wrapping-sums-and-differences) by enumerating reachable carry, borrow, and order states. Exact add, subtract, multiply, shift-left, and total widening read as their mathematical results: under [total arithmetic](contracts.md#total-arithmetic), such a term exists only after discharging representability, so `x < x +! 1` over `u8` holds wherever `x +! 1` can be formed. [Integer certificates](../terminal-psi/integer_certificates.md#elementary-certificate-rules) lists `IntegerCarrierBound`. The mathematical core derives closed relations and records open ones as assumed decisions of this judgment. |
| `SemanticAxiom` | Trusted admission | Cites one verifier-reconstructed axiom proposition; recorded on the acceptance (`propositional_rules.rs`). |
| `Assumption` | Constructive | Cites a scoped premise; `traversal.rs` tracks ambient and discharged-local rosters. |
| `ConjunctionIntroduction`, `ConjunctionElimination` | Constructive | Standard ∧-I and ∧-E over checked conjunct children. |
| `DisjunctionIntroduction`, `DisjunctionElimination` | Constructive | ∨-I injects a proved disjunct; ∨-E checks each case branch under its locally pushed disjunct assumption. |
| `ImplicationIntroduction`, `ImplicationElimination` | Constructive | →-I discharges exactly the pushed premise on exit; →-E applies modus ponens to a checked implication. |
| `EqualitySymmetry`, `EqualityTransitivity` | Constructive | Symmetry and exact-shared-middle composition of proved equalities. |
| `PredicateDenotation` | Constructive-decidable | Definitional conversion through bounded predicate denotation; both sides re-denote to one goal. |
| `ValueEqualityTransport` | Constructive | Substitution along independently proved value equations (the J-rule shape); ambient premises stay unchanged. |
| `IntegerOrderWeakening` | Constructive | Definitional weakening: `a = b` or `a < b` entails `a ≤ b`. |
| `IntegerOrderDiscreteness` | Constructive-decidable | Literal adjacency from `x ≤ c` to `x < c + 1` (outward) and `x < c` to `x ≤ c − 1` (inward), plus open `a < b` to mathematical `a + 1 ≤ b`; sound because integer order is discrete and decidable. The mathematical core derives the outward form and records each use of the inward and open forms as a named instance of this statement. |
| `IntegerSubtractOrder` | Constructive-decidable | `r = a − b ∧ 0 < b ⊢ r < a` over exact fixed integers. |
| `IntegerAddOrder` | Constructive-decidable | `r = a + b ∧ 0 < b ⊢ a < r` over exact fixed integers. |
| `IntegerSubtractAntitone` | Constructive-decidable | `p = m − x ∧ q = m − y ∧ y < x ⊢ p < q` over exact fixed integers with one minuend. For unsigned fixed integers, compares a saturating difference against another saturating difference, a formed exact difference, or a plain value (its difference from zero). Ordered minuends and oppositely ordered subtrahends give nonstrict order; strict order needs one strict operand comparison and a positive larger difference. |
| `IntegerMathOrderTranslation` | Constructive | `a <= b` implies `a + t <= b + t` over mathematical integers, derived from addition monotonicity. Adds no new assumption or finite operation. |
| `IntegerOrderAntisymmetry` | Constructive | Opposite nonstrict integer bounds prove equality from order antisymmetry. Adds no excluded middle or new assumption. |
| `IntegerLessOrEqualTransitivity`, `IntegerStrictOrderTransitivity` | Constructive | Order composition with an exact shared middle; strict chains require at least one strict edge. |
| `IeeeFloatOrderChain` | Constructive-decidable, **provisional** | Composes a nonempty chain of checked IEEE `<` and `<=` premises at exact same-format middle terms. A strict conclusion requires a strict premise; NaN-inclusive complements give no edge. Trusted (not derived by the mathematical core) under [kernel rule admission](foundation.md#admitting-an-arithmetic-rule). Needed by `float_range_delivery/local` to weaken `value <= 0.25` to `value <= 0.5`. An independent 32-encoding IEEE model checks every pair and all 32,768 triples in both permanent formats (including signed zeros, infinities, and NaNs); a twin without the upper bound rejects. |
| `FloatMeaningNormalization` | Constructive-decidable, **provisional** | Composes checked same-format meaning equations by congruence and evaluates closed catalog applications. Cancels binary32 → binary64 → binary32 only when the inner meaning has a binary32 projection or literal witness. Binary64 includes every binary32 finite value (precision 53 ≥ 24, max exponent 1023 ≥ 127, min subnormal exponent −1074 ≤ −149), and both formats preserve signed zeros, infinities, and semantic NaN. Trusted under [kernel rule admission](foundation.md#admitting-an-arithmetic-rule). `exact_narrowing` needs a prior widening guarantee; its twin adds 2^-30 and rejects. A 32-encoding miniature model checks exact embedding, round-trip meaning, and the real checker; three deficient formats expose precision, max-exponent, and min-subnormal failures. Adds no IEEE equality or raw-bit identity. |
| `FloatIntegerConversion` | Constructive-decidable, **provisional** | Transports an exact-integer eligibility goal or IEEE converter condition along a checked same-format IEEE equality to a finite nonzero literal, when a separate checked child proves the substituted goal. Alternatively, checked eligibility for the same source and integer destination entails the converter's canonical finite/toward-zero range conditions. Eligibility requires a finite integral value in exact integer range and excludes negative zero; successful truncation alone proves none of this. Every child keeps its dependencies. Trusted under [kernel rule admission](foundation.md#admitting-an-arithmetic-rule). `exact_integer_cast` admits 42 and −17 and rejects a finite interval permitting fractions. A 32-encoding miniature IEEE model tests real eligibility and precondition certificates in both float formats against signed and unsigned two-bit arithmetic (without claiming authored Core converters). Wrong-source/destination, forged-child, signed-zero, and resource-failure controls verify the boundary. |
| `IntegerFloatExact` | Constructive-decidable, **provisional** | Proves that a live integer is exactly representable in binary32 or binary64. Zero maps to positive zero. For nonzero magnitude, bit length minus trailing zero bits must fit precision (24 or 53) and top exponent must fit the format. An unsigned N-bit carrier embeds when N fits precision; a signed carrier embeds when N−1 fits precision (including its minimum negative endpoint), provided the carrier exponent fits. Checked integer equality transport may substitute a known integer; a rounded conversion never proves exactness. Trusted under [kernel rule admission](foundation.md#admitting-an-arithmetic-rule); the mathematical core records each use as a named instance. `exact_integer_to_float` needs full i32→f64 embedding and sparse i64/u64 values; its interval twin permits 2^24+1 and rejects. A three-bit precision model exhausts the signed 8-bit integer carrier; real certificates cover both permanent formats, carrier boundaries, large powers, rounding near misses, unsigned high bits, and zero. |
| `IntegerOrderSubstitution` | Constructive | Replaces one endpoint through a proved equality; never changes strictness. |
| `IntegerAffineBound`, `IntegerExactAddDefinitionBound`, `IntegerExactSubtractDefinitionBound`, `IntegerCastBound`, `IntegerCorrelatedForbiddenRoots` | Constructive-decidable | Checked witness conversion over the decidable fixed-integer fragment. Each accepted use records the witness's semantic-axiom roster, keeping trusted admissions explicit as premises (`cites_semantic_axioms`). |
| `IntegerRemainderWithinDividend` | Constructive-decidable, **provisional** | The `IntegerAffineBound` form for an exact remainder by a non-literal divisor: `min(a, 0) ≤ a % d ≤ max(a, 0)` once `0 < d` or `d < −1` is proved. Trusted (not derived by the mathematical core), admitted under `kernel-rule-admission` in the [foundation](foundation.md), checked against computed arithmetic on every `i8` and `u8` operand pair, and cites its result equation like the other bound rules. Marked by `AcceptedProofRule::is_provisional`. |
| `IntegerQuotientAtMostDividend` | Constructive-decidable, **provisional** | The `IntegerAffineBound` form for an exact quotient by a value divisor: `a / d ≤ a` once `L ≤ a` (for literal `L ≥ 0`) and `0 < d` are proved; strict `a / d < a` requires `0 < a` and `1 < d`. Used by record-range search to keep probes below the exclusive end. Cites the exact quotient equation. Checked against computed arithmetic on every `i8` and `u8` operand pair under [kernel rule admission](foundation.md#admitting-an-arithmetic-rule). Marked by `AcceptedProofRule::is_provisional`. |
| `IntegerMultipleRemainder` | Constructive-decidable, **provisional** | The `IntegerAffineBound` form for an exact remainder by a nonzero literal divisor (excluding signed `−1`) whose dividend expands over exact add, subtract, multiply, widen, and exact cast into a polynomial with every coefficient divisible by the divisor: `0 ≤ a % d ≤ 0`. Trusted under [kernel rule admission](foundation.md#admitting-an-arithmetic-rule). Needed by Windows relative-name acquisition (`acquisition.omg`) and `integer_multiple_remainder` for `((length * 2) as u16) % 2 == 0`; `OFFSET = 1` twins reject. Inline partial operations owe destination-carrier bounds, and cited operation axioms enter premise closure. Checked against computed arithmetic across every `(value, divisor)` pair of `i8` and `u8`. Marked by `AcceptedProofRule::is_provisional`. |
| `IntegerPowerOfTwoOrder` | Constructive-decidable, **provisional** | `m ≤ n ⊢ 2^m ≤ 2^n` over mathematical integers, with each power written `1 << e`. Takes one nonstrict order premise (mathematical or lifted fixed-integer) with a nonnegative integer literal low exponent; the conclusion must match the two powers in the same order. Rejects a strict premise, open or negative low exponent, reversed conclusion, or mismatched exponent. Trusted under [kernel rule admission](foundation.md#admitting-an-arithmetic-rule) because the core has no power of two to derive it from. Used for parameter-width range goals (`prove/widths.rs`): from `requires N > 0u64`, `2 ≤ 2^N` admits `machine entry<const N: u64>() -> u<N> … { 1 }`, while its `i<N>` twin needs `2 ≤ 2^(N-1)` and rejects. Checked against computed powers for all exponent pairs below 128, with every near miss `m > n` rejected at its premise. Certificate wire tag 28; marked by `AcceptedProofRule::is_provisional`. |

## Structural boundary

- **Definable negation.** `not P` means `P -> Falsehood`, so the proposition
  grammar can state excluded middle (`P OR (P -> Falsehood)`) and
  double-negation elimination (`((P -> Falsehood) -> Falsehood) -> P`). Writing
  these principles does not derive them: they are not licensed for arbitrary
  propositions without supporting premises. Decidable instances can still have
  constructive proofs, and any supplied classical premise stays an explicit
  dependency.
- **Contradiction elimination (`ex falso`).** Constructive: a checked proof of
  `Falsehood` establishes any well-formed goal under the same premises, for
  example via predicate-denotation conversion and conjunction elimination. See
  [contradiction elimination](#contradiction-elimination).
- **Recursion admission (`admission/recursion.rs`).** Constructive well-founded
  induction: a named ranking relation, a proved well-foundedness obligation, and
  a per-edge decrease certificate (the base/step/decrease certificate called out
  by the matching-logic lane).
- **Mathematical core.** Predicative Π/Σ calculus with stratified relevant and
  strict universes—no cumulativity, no self-typing universe, predicative formation
  only. Its checked theorems (such as identity transport via `J`) are re-decided
  definitions, not axioms.

## Contradiction elimination

Named decision: `scoped-contradiction-elimination`, settled 2026-11-03.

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
  `CheckedAssemblyClaim` (`terminal-psi` `proof_bundle/admission.rs`):
  host/provider claims admitted under an installation-profile decision.
- The set-quotient interface (`mathematical_core/quotient.rs`) — seven
  explicitly admitted named mathematical assumptions (`Q`, `project`, `setQ`,
  `sound`, `effective`, `elim`, `beta`) per the
  [quotient specification](quotients.md), with the rest derived by checked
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

The trusted-surface ledger
(`terminal-verifier/src/trusted_surface/reconstruction.rs` + `checker.rs`) lists
every reconstructed fact that `ProofRule::SemanticAxiom` may cite, exhaustively
over `ReconstructedTerminalObligationOwner`, `Terminator`, and
`ReconstructedFactKind`. Every row's `soundness` records `ExplicitlyTrusted`;
this table explains *why* each group is trusted and which rows are not trusted
at all.

| Inventory member(s) | Foundation | Note |
| ------------------- | ---------- | ---- |
| `owner:{scalar-block-invariant, operation, call-requires, nominal-cleanup-requires, contract-ensures}` | Trusted admission | Decides *which* obligations exist; produces derivable obligation propositions to discharge, not inferences. |
| `terminator:{jump, conditional, structural-case, return, return-unit, return-unit-partial-affine, return-unit-nominal-affine, return-structural, crash}` | Trusted admission | Edge/exit axiom transport and per-clause obligation reconstruction; exit sets carry incoming axioms verbatim. |
| `fact:semantic-axiom-roster` | Trusted admission | Ordered, deduplicated proposition set cited by `SemanticAxiom` indices; dominance-order traversal decides membership, not equality. |
| `fact:goal-free-scalar-result`, `fact:scalar-carrier-bounds`, `fact:integer-structural-field-read-range`, `fact:field-store-leaf-equation`, `fact:structural-case-arm` | Trusted admission | Emits result-equality, carrier-bound, and establishment propositions into the axiom roster. |
| `fact:call-{parameter-instantiation, requires-instantiation, ensures-import}`, `fact:content-partition-composition`, `fact:successor-parameter-binding` | Trusted admission | Call-frame premise transport: adds parameter-binding equations and rewritten ensures/requires to the axiom set by reconstruction authority. |
| `fact:boolean-polarity-implications`, `fact:successor-path-transport`, `fact:branch-condition-transport`, `fact:header-invariant-members` | Constructive (certificate-gated) | Every emitted fact must carry its own canonical certificate accepted by the proof checker before joining a premise roster—a re-decided derivation, not a trusted premise. |
| Licensed premise introductions inside `successor-path-transport` and `branch-condition` | Trusted admission | Explicitly enumerated residues admitted on the row: unrejected fixed-shape restatement, literal-adjacency disequality strengthening, equal-terms unsatisfiable arm falsehood, and backward-only boundary truth. |
| `fact:borrowed-storage-restoration-debt`, `fact:crash-site-retention`, `fact:proof-bearing-scalar-goal`, `fact:record-establishment`, `fact:scalar-case-establishment`, `fact:byte-extent-length`, `fact:structural-effect-observation`, `fact:return-result-binding` | Trusted admission | Reconstructed debt, retention, goal, and establishment propositions; the canonical-goal row fixes which proposition a producer may choose. |

Certificate-gated rows require checked derivations from the classified rules and
keep their premise dependencies. Trusted rows record their admissions. The
ledger exposes these routes for review, but exhaustiveness alone does not prove
that reconstruction or rule implementations honor the boundary.

The certificate proof-system marker is 9 and accepts only the current rule
vocabulary. Seal fingerprints and saved artifact operation evidence cover these
canonical encodings, which the stored certificate decoder reads verbatim:

- `ClosedIeeeFloatRelation` (primitive tag 4) decides exact same-format literal
  leaves under IEEE semantics without inferring reflexivity for unknown values.
- `IeeeFloatOrderChain` (rule tag 29) checks every ordered premise certificate
  and keeps its assumption and semantic-axiom closure.
- `FloatMeaningNormalization` (rule tag 30) encodes every ordered premise
  certificate and keeps their full dependency closure.
- `FloatIntegerConversion` (rule tag 31) encodes a Boolean selecting its one- or
  two-child form followed by every ordered child; its closed primitive uses
  tag 5 and distinguishes undefined conversion from evaluation failure.
- `IntegerFloatExact` (rule tag 32) takes no premise children; integer
  substitutions use the ordinary checked equality rule.

These rule extensions do not themselves change stored module or native record
envelopes; the integer exactness proposition advances those envelopes separately.
