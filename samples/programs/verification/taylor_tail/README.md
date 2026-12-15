# An exact Taylor enclosure for rational inputs

A quadratic approximation alone gives no error estimate. For any u32
numerator `a` and denominator `b` with `0 ≤ a ≤ b` and `b > 0`,
[`enclose(a, b)`](taylor.omg) returns an interval for the exponential
Taylor sums at `x = a/b`. Its endpoints are

- `lower / denominator = 1 + x + x²/2`
- `upper / denominator = 1 + x + x²/2 + x³/4`

For example, `enclose(1, 60)` gives [878520/864000, 878521/864000].
The interval has width 1/864000. At x = 1 the width grows to 1/4.
Use this example to study the proof, especially if a quadratic approximation
would be too coarse for an application.

## What Omega checks

The executable computes three u128 integers. The public postconditions
`Scale`, `Quadratic` and `Width` connect those returned fields to exact
natural-number equations. The common denominator is 4b³, the lower
numerator is 4b³ + 4ab² + 2a²b, and the upper numerator adds a³.
The private helper uses the u32 maximum to bound intermediate products.
No division or decimal conversion occurs.

For any natural depth d, consider the sum through degree 3 + d.
After factoring out the cubic term, the remaining multiplier is 1 + T/D.
Here T/D sums the first d products of successive ratios starting with
a/(4b), then a/(5b), and so on. The empty sum has T = 0 and D = 1.

* `first_ratio` checks that the initial offset b + 3(b − a), added to
  3a, gives 4b. Each recursive call increases the offset by b.
* `positive_bottom` proves by induction that D is a successor for every
  positive offset. The initial offset is positive since b > 0.
* `bound` proves D = 2T + R for a natural R. If the next recursive call
  gives D′, T′ and R′, the recurrence uses D = (3a + offset)D′,
  T = a(D′ + T′) and R = offset D′ + aR′. Thus T/D ≤ 1/2.
* `combine` and `enclosure_law` check the exact identity
  `upper × 3D = lower × 3D + 2a³(D + T) + a³R`.
  On denominator 12b³D, the middle term is the cubic term and its
  continuation. The final term is a nonnegative margin.

The executable supplies the actual numerators, denominator and b − a to
`discharge`. That call cites the cubic case (d = 0). The theorem is checked
for arbitrary d and its premises are independent of d. The return contract
also checks the fields after the citation. The quadratic sum itself equals
the lower endpoint.

## Connecting the fractions to an Omega Real

[real_exponential.omg](../../../../source/library/core/math/real_exponential.omg)
constructs the exponential of `factor / (factor + gap)` for natural numbers
with positive sum. This proof-only input covers every rational in [0,1].
The executable above uses u32 inputs and returns u128 fields.

[The tail recurrence](../../../../source/library/core/math/taylor_tail.omg)
is shared by the executable proof and the sequence. For each natural depth d,
[the sequence](../../../../source/library/core/math/taylor_sequence.omg)
represents the degree d + 3 sum as

```text
(constant × D + weight × (D + T)) / (scale × D)
```

[The exponential specialization](../../../../source/library/core/math/exponential_series.omg)
sets constant to three times the quadratic numerator, weight to twice a³
and scale to 12b³. Its `endpoints` and `enclosed` proofs connect the fields
checked in `enclosure_law` to the denominator and both nonnegative margins
of each sample.

For any extension by m terms, `split_sum` puts the prefix and the added
terms on the longer denominator. The `modulus` identity writes this
denominator as (d + 2) times the extra numerator plus a natural remainder.
Since weight ≤ scale, the scaled change is at most 1/d for positive d.
Two samples at positive indices p and q both extend to p + q. The triangle
inequality then bounds their distance by 1/p + 1/q. Omega checks positivity
and regularity before `real::project` forms the Cauchy quotient.

[precision.omg](precision.omg) checks the 1/p guarantee for arbitrary
positive p and any continuation. [real_limit.omg](real_limit.omg) checks
the public construction. This defines the real by this particular Taylor
sequence. The endpoint inequalities are on its representative samples.
There is no quotient order theorem, proof of independence from the input
fraction's spelling, or accuracy result for `exp_billionths` here.

## Reproduce on Linux x86-64

```sh
sample=samples/programs/verification/taylor_tail
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
timeout 780 omega --check --verify "$sample/real_limit.omg" </dev/null
timeout 210 omega --check --verify "$sample/precision.omg" </dev/null
timeout 210 omega --check --verify "$sample/taylor.omg" </dev/null
timeout 300 omega run "$sample/build.omg" </dev/null
timeout 300 omega build --target linux_x86_64 --build-dir "$sample/build" "$sample/build.omg" </dev/null
timeout 15 "$sample/build/omega-program" </dev/null
```

Both executions should print `Taylor enclosures passed` and exit zero.
[main.omg](main.omg) checks exact triples, including zero, one, 1/60 and
the largest u32 denominator.

For a negative check, copy `taylor.omg` to a temporary directory and
replace only `upper: upper` in the final return with `upper: lower`.
Run the same verification command on the copy. The citation still uses
the original upper endpoint, and the checker must reject the return
at `Width`.
