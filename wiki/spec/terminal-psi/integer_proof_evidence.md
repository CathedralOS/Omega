# Integer goals and proof evidence records

The checker reconstructs one fixed question from each operation under [fact validity](fact_validity.md). A producer must prove that exact question from available premises and cannot swap in a stronger or different question. Representability uses [mathematical terms](mathematical_values.md#integer-terms).

## Comparison denotations

[Width-indexed carriers](../language/numeric_values.md#width-indexed-integers) keep arbitrary positive static widths throughout goal construction, constants, evidence, and execution. Host `i64`/`u64`/`i128` limits are not proof rules: endpoints, masks, and arithmetic must never truncate wider questions. Check resource bounds before materializing huge constants or limb storage. Wrapping is modulo `2^width`, and wrapping shift counts are modulo `width` rather than a hardware register mask. Literal and rule formation at width one must not assume `+1` or `-2` fits in `i1`.

Builtin computational-integer comparisons — including unbounded integers and mixed widths or signedness — express the [exact mathematical relation](../language/numeric_values.md#integer-equality-and-order) between the original operands. Reconstruction preserves both source carriers, value identities, the selected comparison, and branch polarity; it must never reinterpret a negative operand as unsigned or truncate a wider one.

Any lowering into narrower forms must preserve that meaning with checked subject correspondence and valid conversion premises; a producer cannot relabel operands to fit a same-carrier schema. Same-carrier limits on the proof evidence rules below restrict those rules, not the source language. Mathematical embeddings keep each source's exact range and identity.

A mixed signed-index/unsigned-length upper-bound branch implies no nonnegativity fact. Bounds and arithmetic safety still need their own premises, and optimization cannot manufacture them from unsigned promotion.

### Same-type integer identity

The elementary equality bridge converts in either direction between a true builtin integer comparison `left == right` and the kernel judgment `Id Carrier left right`. Both subjects must share the same original computational integer type `Carrier` from `i<WIDTH>`, `u<WIDTH>`, `i`, and `u`. Unbounded integers compare by exact value regardless of storage layout.

Both producer and independent receiver check the cited premise in its scope and reconstruct the conclusion for the same operand versions, carrier, and builtin operation. Forward maps evidence of the true comparison to typed kernel identity; reverse maps that identity back to the true comparison. Forming `Id` alone shows only that the proposition is well typed. Mixed carriers, addresses, IEEE comparisons, and user-selected comparisons reject, though checked laws can still prove a user-selected comparison.

## Bounded wrapping equality

The primitive decision proves polynomial equality over one fixed wrapping carrier by reconstructing the difference modulo `2^width`. Every value, literal, and wrapping add, subtract, or multiply keeps that carrier, and bitwise complement is the residue `-1 - value` in that ring. The decision accepts only a zero polynomial; a nonzero residue proves neither disequality nor order. It cannot strip a policy, cancel a nonunit factor, or supply a ranking argument. Its re-decided conclusion enters the mathematical core through the primitive decision bridge while wrapping operations keep their policy-specific meaning.

One equality premise proves another on the same carrier when both endpoint differences have the same polynomial residue up to sign. For example, `left +% offset` minus `right +% offset` equals `left` minus `right`, even when either sum wraps. A common factor of two cannot be canceled because two distinct words can share the same double. The receiver rechecks the full implication with its subjects bound.

## Guarded comparisons of wrapping sums and differences

For a comparison of fixed-width wrapping sums and differences, a proof evidence record can prove that explicit same-carrier comparisons imply the target comparison. Across the word, each addition carries one bit and each subtraction borrows one bit, so the checker can enumerate reachable carry, borrow, and comparison states from the low bit upward. Repeated occurrences of an input use the same bit at each position, and signed order flips the comparison at the sign bit. The implication holds when every final state meeting the guards also meets the target. Applying it requires evidence for every guard; exceeding work bounds proves nothing.

## Bounded bitwise comparisons

A primitive decision compares same-width AND, OR, XOR, and complement expressions for equality or order over one fixed integer carrier. Because each result bit depends only on input bits at that position, the receiver checks every Boolean assignment to distinct atoms, evaluating the whole word per row to preserve literal masks. Repeated atoms must name the same typed term. Equality holds only when both sides agree at every bit on every row within work limits.

For order, each bit may pick its own input assignment. At a given position, the maximum comparison is greater if some assignment gives left 1 and right 0, less if every assignment gives left 0 and right 1, and equal otherwise. The highest non-equal bit decides the maximum word comparison (flipping both sign bits first for signed order). The receiver accepts the requested strict or non-strict bound only when this maximum satisfies it.

## Canonical scalar goals

Let `MIN` be the carrier minimum. Conjunction and disjunction order below is canonical.

| Goal | Canonical question |
| --- | --- |
| Unsigned nonzero divisor or exact division definedness | `1 <= divisor`. |
| Signed nonzero divisor | `(divisor <= -1) OR (1 <= divisor)`. |
| Signed exact division/remainder definedness | `(divisor <= -2) OR (1 <= divisor) OR ((divisor <= -1) AND (MIN + 1 <= dividend))`. |
| Signed one-bit nonzero divisor | `divisor <= -1`. |
| Signed one-bit exact division/remainder definedness | `(divisor <= -1) AND (0 <= dividend)`; `-2` and `+1` do not inhabit this carrier. |
| Exact shift count | `0 <= count < value_width`. |
| Exact cast/add/subtract/multiply/left-shift representability | The operation's mathematical expression lies in the destination/result carrier. |

Exact subtraction also allows `address - u64 -> address` and same-model `address - address -> u64`. Each operand keeps its carrier; equal widths never convert counts to addresses. The mathematical difference must be nonnegative and fit the result carrier. Address distances keep their upper count bound because address width need not match count width. A nonliteral address subtraction cannot become fixed-integer wrapping arithmetic.

Wrapping and saturating divide and remainder still require a nonzero divisor; exact division also forbids signed `MIN / -1`.

Closed shift counts reduce to truth or falsehood. Symbolic signed counts keep both bounds in canonical order: the value-leading upper bound before the literal-leading lower bound. Unsigned counts drop the carrier-implied lower bound. A count carrier may imply the entire goal. Address carriers and mismatched operand types reject for shift goals.

Branch facts keep the chosen Boolean or integer predicate polarity. Integer order complements flip endpoints, and integer disequality keeps both possible orders. Checked literal adjacency turns unsigned `divisor != 0` into `1 <= divisor` and signed nonzero into the ordered two-sign disjunction. These are branch consequences, not arithmetic search or alternate operation goals, and they follow successor substitution and all-path premise rules. Integer complement laws do not apply to IEEE comparisons.

A strict branch `left < right` between same-carrier fixed-integer SSA values also excludes its endpoints: `left <= MAX - 1` and `MIN + 1 <= right`. The verifier derives these from the predicate and declared carrier with checked endpoint arithmetic; they apply only to those values on that branch, where existing endpoint proof evidence records can then prove one-step increments or decrements safe.

## Elementary proof evidence rules

Every child proof checks independently, matching exact typed identities and endpoints rather than spelling. [Required automatic discharge](../proofs/contracts.md#required-automatic-discharge) lists the goals every checker must discharge automatically.

| Rule | Permitted conclusion |
| --- | --- |
| `DisjunctionElimination` | From a checked disjunction and one ordered proof per arm, conclude the same goal in every arm. Each arm adds only its own alternative to ambient assumptions; discharged alternatives are not ambient requirements. |
| [Same-type integer identity](#same-type-integer-identity) | Convert between a proved true builtin comparison and typed kernel identity on the same integer subjects. |
| `EqualitySymmetry` | Reverse one proved scalar equality, keeping its child citation. |
| `IntegerOrderWeakening` | Integer equality or strict order implies `<=` over the same ordered endpoints. No Boolean-to-integer order or reversal. |
| `IntegerOrderSubstitution` | Replace one endpoint of `<` or `<=` using a proved integer equality in either direction, keeping the other endpoint and relation kind. |
| `IntegerMathOrderTranslation` | From mathematical `left <= right`, conclude `left + offset <= right + offset` for a well-formed mathematical integer term `offset`. The child checks independently, all embedded values stay scoped, and no finite arithmetic or overflow authority is added. Strict premises are excluded. |
| `IntegerMultiplyOrder` | From mathematical `0 <= factor` and `left <= right`, conclude `factor * left <= factor * right`, or the mirrored form `left * factor <= right * factor`. Both children check independently over mathematical integers, leaving finite carrier bounds and overflow authority untouched. Unproved factor nonnegativity, strict or reversed premises, mismatched factors, or unproved operands reject. Derives inside the mathematical core from checked multiplication monotonicity. |
| `IntegerOrderAntisymmetry` | From proved `left <= right` and `right <= left` over the same fixed non-address integer carrier and exact identities, conclude `left == right`. Strict, missing, or mismatched premises reject. |
| `IntegerStrictOrderTransitivity` | Combine `first < middle` with `middle <= last`, `first <= middle` with `middle < last`, or two strict orders to conclude `first < last`. Shared middle and endpoints must match exactly, all sharing one scalar integer type (carrier, signedness, width) or all mathematical integers; mixed domains and IEEE relations reject. |
| `IntegerOrderDiscreteness` | Three forms. Outward: shift one literal endpoint of fixed-integer `<=` to its outward neighbor to get `<` (e.g., `1 <= length` to `0 < length`). Inward: shift one literal endpoint of fixed-integer `<` to its inward neighbor to get `<=` (e.g., `length < 8` to `length <= 7`). Both check adjacency inside the shared carrier, excluding wrap and address carriers. Open: from `left < right` (mathematical or fixed-integer read mathematically), conclude mathematical `left + 1 <= right` for the same `left` and `right`, with no literal or carrier check needed. All three forms derive inside the mathematical core from the checked inductive integer theory. |
| `IntegerCarrierBound` | Accept `MIN <= value` or `value <= MAX` for a fixed-integer SSA value of matching signed width. For an `address` SSA value, accept `0 <= value` regardless of target. Its mathematical form bounds `MathValue` by the retained carrier endpoints, including an address model's width, without granting conversion or storage authority. For an address model's `MathValue`, it also accepts `value < limit` when `limit` normalizes to `MAX + 1` (such as `value < 2^64` for 64-bit addresses), even if `limit` is compound or open. No other strict, compound, or narrower bound qualifies. |
| `IntegerSubtractOrder` | From exact fixed-integer `result = original - decrement` and `0 < decrement`, conclude `result < original`. All operand identities and types must match; wrapping subtraction and nonstrict positivity reject. |
| `IntegerAddOrder` | From exact fixed-integer `result = original + increment` and `0 < increment`, conclude `original < result`. All operand identities and types must match; wrapping or saturating addition and nonstrict positivity reject. |
| `IntegerSubtractAntitone` | From exact fixed-integer `smaller = minuend - large`, `larger = minuend - small`, and `small < large`, conclude `smaller < larger`. Both differences must share one exact minuend term and carrier, with each subtrahend matching its order endpoint. |

Reflexive integer order can use reflexive equality plus weakening. Closed strict comparisons use the closed-integer primitive; relating an evaluated operand requires explicit equality substitution, never trusted constant folding. The same primitive also accepts an open relation whose sides differ by a constant after ring normalization over the same atoms (such as `value < value + 1` or `factor * (left + right) == factor * left + factor * right`). It also accepts a fixed-integer equality whose sides match modulo `2^width` after normalizing [wrapping arithmetic](#bounded-wrapping-equality). It reads exact add, subtract, multiply, left shift, and total widening as mathematical results, matching [total arithmetic](../proofs/contracts.md#total-arithmetic): an exact term exists only once its representability is proved, so `value < value +! 1` over `u8` holds wherever `value +! 1` exists and says nothing when `value == 255`.

Equality and order between two closed literals of one fixed-integer or address carrier also have `Truth` or `Falsehood` predicate denotations, decided by the primitive judgment's signed full-width literal comparison (never open storage reads, arithmetic expressions, or IEEE relations). For example, transitivity on `3 <= counter` and `counter < 3` gives `3 < 3`, whose `PredicateDenotation` is `Falsehood`; converting `Falsehood` to `Falsehood AND goal` and eliminating the conjunction then closes an impossible arrival without pruning it or adding an integer-contradiction rule. Both bound citations stay dependencies, and conditional bounds stay inside their implication or case scope. This is constructive [scoped contradiction elimination](../proofs/classicality.md#contradiction-elimination), not classical proof by contradiction. Code pruning and [unreachable-branch warnings](../language/state_contracts.md#unreachable-branches) are independent of accepting that proof.

## Ordered endpoint proof evidence records

### IntegerAffineBound

This rule replays ordered endpoint transformations, not only affine maps. Its child proves the starting bound, and its witness names the root, target, source-ordered definition indices, and an aligned optional literal-landing index per definition.

Each non-chain literal is either embedded with its exact type or pinned by a strictly earlier same-carrier equality. Every cited landing enters premise closure before its definition. Missing, late, unused, ambiguous, redirected, or mistyped landings reject.

The checker replays exact add, subtract, multiply, divide, remainder, and left/right shifts in definition order, checking continuity, carrier and operand identity, count bounds, and endpoint arithmetic. Zero divisors, signed exceptional division, mixed carriers, unlanded runtime counts, negative or out-of-width counts, stale or reordered definitions, and target drift reject. Endpoint arithmetic failure rejects rather than wrapping.

Direct exact addition and subtraction compute their endpoint in mathematical
integers. A mathematical endpoint may exceed the operation's carrier. When
a proof carries the bound onto the operation's stored result, the checker
requires that endpoint to fit the result's carrier.

Direct saturating addition and subtraction select the same operand endpoints
as exact arithmetic. The kernel clamps the result to the declared carrier's
minimum and maximum, including when either endpoint exceeds 128 bits.

Direct wrapping addition and subtraction require both bounds of each operand.
The kernel computes the smallest and largest results as mathematical integers.
It uses either endpoint only if both fit the declared carrier.

A direct exact shift witness names the shifted value as its root and the shift
expression as its target. Its child proves one literal endpoint of the value
and fixes the count or bounds it within `0 <= count < width`. The kernel
chooses the count endpoint that gives the weakest result bound for the
requested direction and sign. It checks right shifts with sign extension on
signed carriers and zero fill on unsigned carriers. A direct left shift maps
the endpoint into mathematical integers so it can be used to prove
representability before the operation runs.

The checker also replays a same-carrier bitwise AND or OR step whose other operand is a literal (embedded or fixed by a cited landing):
- `value & mask` with literal `mask >= 0` has image `0..=mask` for any `value`, so a `Truth` child suffices.
- `value | constant` with literal `constant >= 0` keeps the lower endpoint and sets the upper endpoint to the smallest all-ones mask covering both the root's nonnegative upper endpoint and `constant` (`-1` if that endpoint is negative); it requires a real root bound.

The witness can cite a result definition or name the bitwise expression as its
target. A direct expression uses an embedded literal. Negative literal operands reject, and operands not fixed by a literal or cited landing reject even if an earlier axiom bounds them.

A witness may also name the operation itself as its target, `value & mask` or `value | constant` with the literal embedded in the term and `value` the root, and cite no definition and no landing. It replays the same one step. A negative literal, a literal of another carrier, or a second operand that is not a literal rejects.

A witness whose chain is exactly one such AND or OR step, cited or direct, may instead take a child that is the conjunction of two nonstrict literal bounds on the root, `lower <= value` and `value <= upper`, with `0 <= lower <= upper`. The first member selects the end the rule concludes and the second supplies the other end of the range. Let `suffix_bits` be the bit length of `lower xor upper`, `low_mask = 2^suffix_bits - 1`, and `prefix` be `lower` with its low `suffix_bits` bits cleared. Every `value` in `lower..=upper` equals `prefix | (value & low_mask)`, because `lower` and `upper` agree above bit `suffix_bits`. So the rule concludes:
- for `value & mask`: `(prefix & mask) <= value & mask` or `value & mask <= (prefix & mask) | (mask & low_mask)`;
- for `value | constant`: `max(lower, prefix | constant) <= value | constant` or `value | constant <= prefix | constant | low_mask`.

It works for signed and unsigned fixed carriers of any width, and every endpoint is nonnegative and no larger than the carrier holds, so nothing overflows. Reject a strict bound, a bound on another value, two bounds on the same side, a negative `lower`, `upper < lower`, a third member, and a chain with any other step. Acceptance records this as `IntegerBitwiseLiteralWithinPrefix`, a provisional row of the [proof evidence rules](../proofs/classicality.md), rather than `IntegerAffineBound`.

Unsigned wrapping remainder also admits the nonzero-divisor remainder step, intersecting the proved dividend upper bound with `divisor - 1`; the unconditional remainder image stays a valid conclusion. A direct exact remainder expression with a literal divisor uses the same endpoint rule without an invented definition. Zero divisors reject, and direct signed remainder also rejects `-1` because type validity alone does not exclude signed minimum.

For a runtime unsigned fixed-carrier divisor, the witness may root at that divisor and cite either the remainder expression or one canonical `result = remainder(dividend, divisor)` definition. A checked `0 < divisor` or `1 <= divisor` child then proves `result < divisor` for Exact, Wrapping, and Saturating unsigned remainder. The dividend keeps its declared carrier and identity, and the definition stays in premise closure. A `Truth` child, an unrelated positive value, or a signed carrier rejects. Remainder formation and result availability remain separate verifier checks.

For an exact remainder with a non-literal, unlanded divisor, the witness may root at the dividend and cite one canonical `result = remainder(dividend, divisor)` definition with no landing. Its child is the ordered conjunction of one nonstrict literal bound on the dividend and one divisor premise (`0 < divisor`, or `divisor < -1` on a signed carrier). The rule concludes `result <= max(upper, 0)` from `dividend <= upper`, or `min(lower, 0) <= result` from `lower <= dividend`: a truncating remainder is zero or matches its dividend's sign without exceeding its magnitude. It works for signed and unsigned fixed carriers of any width and never overflows endpoints. The divisor premise rules out zero, `-1`, and thus signed `MIN % -1`. Reject strict dividend bounds, `0 <= divisor`, `divisor < 0`, `divisor <= -1`, premises on other values, `Truth` children, Wrapping or Saturating remainders, or a dividend equal to the divisor or result. Acceptance records this as `IntegerRemainderWithinDividend`, a provisional row of the [proof evidence rules](../proofs/classicality.md), rather than `IntegerAffineBound`.

For a direct exact remainder expression with a runtime divisor, four child
bounds can establish that the inputs stay away from zero divisors and the
signed minimum divided by `-1`. The kernel bounds the result by the
dividend's sign and magnitude, and by one less than the greatest possible
divisor magnitude. The bound uses the intersection of those limits, whether
the divisor stays positive or stays negative.

The same witness over an exact quotient `result = divide(dividend, divisor)` with a value divisor proves `result <= dividend`. Its child is the ordered conjunction of `lower <= dividend` (for a carrier literal `lower >= 0`) and `0 < divisor`: a nonnegative integer divided by a positive integer, truncating, lies between zero and the dividend. The dividend premise is required on unsigned carriers too (supplied by the carrier bound) and excludes negative dividends on signed carriers. The divisor premise excludes zero, negative divisors, and signed `MIN / -1`. It relates two values of one fixed carrier at any width without endpoint arithmetic. Reject strict or negative dividend bounds, `0 <= divisor`, premises on other values, swapped premise order, `Truth` children, strict or reversed conclusions, or Wrapping quotients. Acceptance records this as `IntegerQuotientAtMostDividend`, also a provisional row.

Consider an exact remainder by a nonzero literal divisor (or an SSA value pinned to one by a cited earlier equality) on a fixed non-address carrier, excluding signed `-1`. A witness with `root == target` (the remainder expression or its canonical result value) proves `0 <= target` and `target <= 0` when the dividend expands over exact add, subtract, multiply, widen, and exact cast into a polynomial where every term either has an integer coefficient divisible by that divisor or contains an addend/factor backed by an independently checked zero-remainder premise (`term % divisor == 0`) on the same carrier and exact same `divisor`. Every cited zero-remainder premise enters premise closure alongside the exact operation definitions. Steps unfolded via cited earlier `definition_axioms` already completed in their carrier and enter premise closure; any inline partial exact operation inside the dividend must carry its exact carrier bounds in `root_bound` (`Truth` only when no inline partial operation appears). Zero divisors, signed `-1`, non-multiple terms without a matching zero-remainder premise, mismatched divisors, wrapping or saturating arithmetic, unused or reordered definitions, and missing inline bounds reject. Acceptance records this as `IntegerMultipleRemainder`, a provisional row of the [proof evidence rules](../proofs/classicality.md).

An additive translation word also supports comparing the target directly with its root. Its child proves `root <= root` plus every independently reconstructed no-wrap condition for the word's Wrapping steps. Net displacement gives `target < root` when negative and `root < target` when positive; zero displacement proves no strict relation. Each step keeps its exact subject and carrier, so a condition on the final result cannot replace a missing intermediate check. Saturating and non-additive steps do not qualify. The mathematical-core bridge re-decides the same conditional mapping and keeps its definition, literal, and bound premises under the rule-instance decision contract.

For affine maps, positive coefficients keep bound orientation and negative ones flip it; zero keeps the cited orientation and maps to the constant offset. Mapped endpoints must fit the checked carrier.

A `Truth` child is valid only when the carrier and literal determine a total image: multiply by zero, remainder, full-carrier-safe division, right shift, or zero-count left shift. It never asserts that an arbitrary endpoint is safe.

Direct exact arithmetic forms cite independently proved operand endpoints. Multiplication uses four ordered endpoints and recomputes all four unbounded corner products. Correlated forms keep the authored factor sign and carrier-endpoint quotient check, with an earlier literal landing when the endpoint is an SSA value. Exact add and subtract may cite an independently proved complementary endpoint equation. No form may cite the operation's own future result equation to prove itself safe.

### IntegerCastBound

This witness binds a nonempty, source-ordered, contiguous conversion chain to its root, target, and fixed-native carrier sequence. Every exact semantic equality uses canonical result orientation and exact adjacent identity.

The checker replays validator-legal partial exact casts and strict widening identity edges. The surviving root interval is the intersection of all carriers; narrowing and cross-sign casts are never treated as total or lossy. Stale, reversed, discontinuous, cyclic, unsupported, or redirected chains reject.

A checked root-bound child maps the same mathematical endpoint into the final carrier and records every definition in premise closure. A `Truth` child is allowed only for an exact endpoint of the checked carrier intersection. Wrong orientation, target, or mapped endpoint rejects.

The root may be an admitted integer expression, not just a named SSA value. The first cast equation must keep that exact expression and validate all nested identities and types, and no cast output may appear inside the root. This transports proved bounds without authorizing formation of a partial operation inside the expression.

A strict or inclusive mathematical comparison may also keep a live opposite endpoint while the checked chain replaces the root with its target, leaving strictness, endpoint side, and the entire opposite term untouched. Mixed source carriers keep their mathematical comparison without introducing a common carrier or justifying a partial cast's formation. Replay derives this step from cast identities and order substitution with no per-instance rule axiom.

### Correlated forbidden roots

`IntegerCorrelatedForbiddenRoots` handles exact signed division and remainder with two nonempty, disjoint, source-ordered affine definition branches sharing one direct fixed-native signed machine parameter. Both branches need exact prior literal landings and nonzero checked coefficients.

The checker replays both branches and selects the tightest unary signature bounds strictly inside the carrier limits (keeping the first equal bound in ledger order), binds their exact identities, and solves integer-lattice roots for divisor zero and `-1`. A `-1` root is forbidden only where the dividend evaluates to `MIN`. The witness boundary must equal the reconstructed semantic-axiom count, and the root must be a verifier-supplied machine parameter.

Only an empty checked forbidden-root set proves the unchanged `ExactDivisionDefined` goal. Partial safety, nonempty forbidden roots, branch/order/carrier drift, changed bounds, nonparameter roots, arithmetic failure, or a forged conclusion reject. Definition/landing premises and requirement-bound premises stay recorded separately.

## Witnesses are not proofs by themselves

Producer-visible affine, cast, shift, and forbidden-root checkers verify normalization and identity only. Their outputs establish no root premise, machine-parameter custody, surrounding arithmetic, or operation safety.

An exact-shift chain records each direction, count, operation index, and any strictly earlier count-landing index. Counts satisfy `0 <= count < width` and operation indices strictly increase. Mixed left and right shifts stay ordered rather than collapsed into a net count, and chain validity alone never proves left-shift representability.

A witness gains proof authority only through its specified proof evidence rule and checked premises. Producer search frontiers, indexes, candidate preferences, and module layout are implementation details, not extra proof rules or changes to the canonical goal.
