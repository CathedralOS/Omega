# Rounding the exponential on a fixed grid

For signed inputs, finer steps or natural logarithms, see [Fixed-point exponentials and logarithms](../exp_log/README.md).

This sample checks every supported input against an independent mathematical reference.
For integer indices 0 through 512, line index + 1 of [expected_stdout.txt](expected_stdout.txt)
is exp(index / 256) rounded to the nearest billionth and stored as an integer in billionths.
For example, the final line is 7389056099. The guarantee covers this grid only.

Use `{omega}/language/core/math/exponential.omg` and call `|exponential|::exp_q8_billionths(index)` with a u64. The caller must prove index <= 512. Input 256 represents 1 and returns 2718281828. Keep the result in billionths to preserve the guarantee.

The [library implementation](../../../../source/library/core/math/exponential.omg) evaluates the degree-16 Taylor polynomial at index / 512 using
integer arithmetic scaled by 10^15 and squares in base 10^9. The independent forward sum in [arithmetic.omg](arithmetic.omg) rounds each term outward and squares both endpoints exactly in u128.
Build checks that the interval falls strictly inside the rounding cell for the original 257 inputs and the new endpoint before
selecting a product. The executable checks all 513 intervals and checks each term by cross-multiplication and
prints the results. Neither reads the expected output.

[exponential_series.omg](exponential_series.omg) constructs rational partial sums for
nonnegative x = factor / (factor + gap) with a positive denominator. At depth d
the sampler includes terms through order d + 1. The two identities in
`cauchy_bound` give the exact change for any number of further terms and a
nonnegative witness that the change is at most 1 / (d + 1). The proof uses
induction in Omega. It does not assume the convergence of the series.
`sample_positive` proves that both the rational sum and its square have
positive denominators at every depth. The first factorial divisor is twice
the positive input denominator. Every following divisor adds the same
positive stride, so induction covers the whole product.

The library squares its approximation. `squared_approximants` samples the
squares of the same rational sums. `sample_ceiling` bounds each unsquared
sum by three, so the sum of any pair is at most six. Multiplying by the
change between them bounds the change of their squares. For common
denominator P and squared numerator change G, `squared_cauchy_bound`
proves 6P² = (d + 1)G + R with G and R natural. Thus every extension
changes the squared value by at most 6 / (d + 1). Taking d = 6k makes
this less than 1 / k for any positive k.

`exponential_samples` packs the squared sum at depth 6k for each index k.
`packed_positive` checks its denominator. For positive indices m and n,
`packed_regular` bounds the distance by 1/m + 1/n. Both samples extend to
depth 6m + 6n. The rational triangle inequality combines the two extension
bounds.

[exponential_real.omg](exponential_real.omg) constructs an Omega `Real` from
this sequence. The input represents half the requested argument. On the grid,
use factor = index and gap = 512 − index. The resulting real is the limit
of the squared Taylor sums at index / 512. The checker verifies positivity
and regularity at fresh arbitrary indices before accepting the projection.
The zero arguments in the final call select an instance of the helper.
Its proof covers every index.

The upper sum counts term 16 twice. The proof machine `bounded` establishes by induction
that the denominator equals the tail numerator plus a natural remainder. With factor
equal to the index, initial gap 8704 − 2 × index, stride 512 and unit 1, the successive
ratios are index / (512 × order) starting at order 17. Multiplying the resulting bound
by term 16 covers every finite continuation. Omega checks that identity and the
rounding and term contracts separately.

## Checking the enclosure in Omega

Run the Omega checks below without installing Lean. The arithmetic proof uses
natural-number identities with nonnegative remainders to express inequalities.

* `advance_bounds` transports a term enclosure through multiplication by the
  index and division by 512 times the order. The executable checks both
  directed cross-products for all 16 terms at the current index.
  After each check, `remainders` constructs the two nonnegative differences
  and proves the exact equations for `discarded` and `added` over core Nat.
* `initial_bounds` starts the term and sum at 10^15 over denominator one.
  `advance_sum` carries both enclosures forward. For divisor D and current
  denominator P, the new denominator is DP. The old sum numerator and
  both sum errors are multiplied by D before adding the new term and
  its errors. This avoids rounding the exact sum at each step.
* `finish_sum` takes those bounds and the two positive margins. For a tail
  with denominator Q it preserves each margin multiplied by (PQ)², plus
  a nonnegative remainder. The upper endpoint includes one extra copy
  of the upper bound on the last term.
* `grid_coordinates` proves by induction that the forward recurrence
  followed by a recursive tail gives the exact numerator and denominator
  of the original sampler. The numerator includes the fixed-point scale.
  The initial state already includes order one, so depth 15 reaches
  order 16. The next divisor is then 8704.
* `grid_rounding` combines those identities with `finish_sum`. Given the
  three prefix equations and the two strict margins, it puts every
  later squared sample inside the same rounding cell. The five premises
  are independent of the number of later terms.
* `prepend` combines the two checked step identities with a suffix starting
  at the next divisor. It proves the product equality for the longer trace
  and identifies both new sums with those of the proof state.
* `sum_trace` proves the three prefix equations by induction over the rows
  after order one. Each row holds both rounded terms and both remainders.
  Equality of `actual_products` and `expected_products` checks each pair
  separately, including the divisor increment.
* `trace_rounding` takes a single equality between the two product lists
  for the entire nonempty trace. It extracts the order-one equations and
  the equality for the remaining rows. `twice_stride` identifies the second
  divisor with the starting divisor in `audit_prefix`. The result bounds
  every later square using the margins on the computed endpoints.
* `squared_enclosure` uses `bounded` through `extend_enclosure`. Take the
  partial sum to be lower + below, its upper bound to be that sum + above,
  and the upper bound on its last term to be term + term_room. After clearing
  denominators, both squared errors are sums of products of naturals for
  **every** finite continuation, including the empty one.
* `split_square` and `residual_bound` describe the library decomposition
  in base 10^9 with a second divisor of 1000. The independent verifier
  uses full-width products, avoiding that decomposition.
* `rounding_cell` transports the two strict margins checked by `inside` to any
  rational in the resulting interval. The executable checks the actual value
  before printing it. Reject any nonzero exit even if a prefix was printed.
* `stable_rounding` combines the squared enclosure and the rounding cell.
  It takes the two original margins as successors, so neither can be zero.
  Each resulting margin includes the original margin multiplied by the
  squared tail denominator, plus a natural remainder. For a positive
  denominator the original gap therefore persists after division at every
  depth. This uniform gap matters because a sequence can otherwise approach
  a rounding midpoint from one side.

For the executable scale S = 10^15, the center in the squared identities
is answer × 10^6 × S and half is 500000 × S. A common denominator for
the exact partial sum and term multiplies both by its square. The check
in `inside` uses the squared scale directly. Its contract expresses both strict
comparisons as a gap of at least one in mathematical integers. The accepted endpoint limit of 10^17
keeps each square below 10^34 + 1, well inside u128.

[equations.omg](equations.omg) defines the shared product, sum and margin
identities. For each answer, `collect` writes a sixteen-row certificate.
Each row stores the lower and upper terms and both remainders. The producer
uses (17 − remaining) × 512 as its divisor.

`snapshot` reads one shared array into four blocks of four rows. Its contract
ties each of the 64 fields to the original array position. The validator
starts both terms and sums at 10^15 and advances the divisor from 512 to
8192 in steps of 512. It checks the products in u128 so even an arbitrary
u64 remainder fits. The validator uses no division.

A zero lower sum signals a failed block. A valid sum starts positive and
only increases. Before accepting, `certify` checks all four block results.
When `result.valid` is true its contract gives 37 facts about the input
certificate, the index, the proposed answer and `result.evidence`.

* The index plus the stored gap equals 512.
* The sixteen lower and sixteen upper step equations hold separately.
* The two endpoints are the sums starting at 10^15. The upper endpoint
  includes the last upper term a second time to bound the tail.
* The two margin identities use the proposed answer in billionths.
  `inside` excludes ties on both sides. `margins` returns the predecessor
  of each strict gap, so adding one gives a positive witness even when
  the predecessor is zero.

[Row snapshots](row_snapshot.omg) prove the consequence of these facts for
the same `Certificate` and `Evidence` types. `capture` projects the four
unsigned fields of a row into a `Steps::Next` value. `extend_products`
adds four rows to a suffix whose product lists already agree.
`certificate_rounding` starts with the empty suffix, adds the four blocks
from last to first and recovers the margins for the full sums.
It invokes `trace_rounding` with the first row and the remaining fifteen.
Its two conclusions place every later squared sample strictly inside
the cell for the supplied answer, with the original positive margins.

On success, `validates` calls `discharge` with the original certificate,
index, answer, the evidence returned by `certify` and a step of 512.
The executable checker requires all 37 equations at that call. It reads
the bundled unsigned projections as exact integer embeddings. The kernel
reads the same premises over naturals and checks the explicit citation
of `certificate_rounding` at zero additional terms, which is order 16.
No premise depends on the additional depth, so the same certificate also
meets the hypotheses of the general theorem for every continuation.
The running call receives no new assumptions from the proof.

A failed check returns false before reaching the citation. The proof
is conditional on validation succeeding. The 513-line execution check
covers success for this implementation on the full grid. Build keeps its
separate unrolled interval check within its evaluation budget.

Omega defines the exponential by its Taylor limit on this interval.
The independent theorem below uses Mathlib’s real exponential.

[Exponential.lean](Exponential.lean) proves a strict error below 1/2000000000 for the
integer model using Mathlib's real exponential remainder theorem. It also proves that
raising the last output by one billionth violates the bound. A Lean evaluation guard
compares the exact output fixture with the modeled answers, including line endings.
The proof covers the mathematical model. Comparing output connects it to each execution.
Lean is optional for running the sample.

## Check from the repository root

With the repository toolchain installed, run the normal sample gate.

```sh
sample=samples/programs/verification/exponential_grid
timeout 240 omega --check --verify "$sample/exponential_series.omg" </dev/null
timeout 330 omega --check --verify "$sample/row_snapshot.omg" </dev/null
timeout 1050 omega --check --verify "$sample/exponential_real.omg" </dev/null
timeout 30 omega --check --verify "$sample/arithmetic.omg" </dev/null
timeout 1800 ./target/release/xtask sample-gate --filter "$sample" --no-cache </dev/null
```

To check the reference separately, use Lean 4.36.0 and set MATHLIB to a Mathlib checkout
at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with its compiled dependencies available.

```sh
export LEAN_PATH="$(cd "$MATHLIB" && lake env printenv LEAN_PATH)"
timeout 60 lean samples/programs/verification/exponential_grid/Exponential.lean </dev/null
```

The axiom report for Grid.accurate should list propext, Classical.choice and Quot.sound.
