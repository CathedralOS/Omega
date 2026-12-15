# Products of regular Cauchy sequences

A product can amplify the error of either input. The
[product library](../../../../source/library/core/math/real_multiplication.omg)
chooses a sampling rate from the input sequences. It works with exact
rational samples and accepts arbitrary natural precision indices.

At positive index n, a regular sequence differs from its first sample
by at most 1 + 1/n. Each denominator is at least one, so the absolute
numerator of the first sample plus two bounds every positive sample.
Let K be the larger of those two bounds. Reading both inputs at 2Kn
makes each factor contribute at most half of the allowed variation
between product samples. The library proves positive denominators at
every index and regularity at all pairs of positive indices.

Changing representatives can change K. For two pairs with bounds K
and L, the pointwise comparison uses the common index 5(K + L)n.
Given the input distance bounds there, the product distance is at
most 4/n. The argument to `common` and `related` is the predecessor
of n, so neither theorem needs a separate nonzero premise.

[The consumer](product.omg) checks the proofs and projects a sequence
into `Real` given evidence that the supplied output is the product
sequence. [The quotient consumer](real.omg) calls `|real|::multiply` on two
opaque real numbers. The quotient operation constructs the output internally
and uses the pointwise comparison to prove independence of representatives.
This replaces the old bodyless `Real::multiply` declaration.

From the repository root with Omega on PATH, run

```sh
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
timeout 240 omega --check --verify samples/programs/verification/real_multiplication/product.omg </dev/null
timeout 300 omega --check --verify samples/programs/verification/real_multiplication/real.omg </dev/null
```

To check rejection in a copy, replace the last call's `output` argument
with `pair.left`. The equality supplied for the product cannot justify
projecting one factor.

## Commutativity on representatives

[The commutativity example](commutativity.omg) proves equality in `Real`
after projecting the two products. Both input orders have the same
maximum magnitude bound and therefore choose the same sample index.
Commutativity of rational multiplication gives equal samples. Their
distance meets the convergence bound at every positive index, which
justifies equality of the projections. Callers supply arbitrary regular
representatives for this theorem.

```sh
timeout 240 omega --check --verify samples/programs/verification/real_multiplication/commutativity.omg </dev/null
```
