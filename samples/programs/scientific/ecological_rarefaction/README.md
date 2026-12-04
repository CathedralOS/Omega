# Ecological rarefaction

This independent application calculates species richness when drawing labeled
individuals uniformly without replacement. It emits every richness bin from
0 through the number of supplied species, including impossible bins, followed
by exact rational expectation and variance for each requested depth. Zero-count
species retain their bins but never contribute richness. Query order and repeated
depths are preserved. Zero queries emit the community header and no depth rows.

Input is one ASCII line followed by EOF:

```text
S count_1 ... count_S Q depth_1 ... depth_Q
3 1 2 3 7 0 1 2 3 4 5 6
```

There must be 1–12 nonnegative abundance counts totaling 1–32 individuals and
0–16 depths in `[0,N]`. Tokens contain one or two decimal digits. Spaces, tabs,
and CR are separators; LF terminates the record. The buffer admits at most 255
bytes before LF (or at most 255 bytes with exact EOF). Additional records,
negative numbers, malformed or missing tokens, excessive dimensions, and
out-of-range depths are refused with `ERROR invalid_input` and exit 64. Exit 0
means all requested results were emitted. No authority grants or file/network
access are part of this application's input flow.

For each depth, `denominator` is `choose(N,depth)`, and each `bin=R numerator=W`
is the exact combinatorial count of individual subsets with richness R.
`expectation_numerator/expectation_denominator` and
`variance_numerator/variance_denominator` are exact, unreduced rational values.
The output therefore has no decimal-rounding loss. For counts 1,2,3 at depth 2,
the richness weights are 0,4,11,0 out of 15, expectation is 26/15, and variance
is 44/225.

The private kernel multiplies bounded species generating polynomials. Counts
never exceed `choose(32,16)=601080390`. Moment arithmetic centers at floor(E)
before multiplying by the denominator: its worst-case bound is
`37*choose(32,16)^2 < 2^64`. This avoids overflowing the uncentered squared
moment intermediate while preserving the exact result. The accumulation helper
receives a fixed-array row reference returned by a selector; writes reach the
original DP matrix. Compiler regression controls
cover returned, forwarded, generic and shared row loans and reject access
escalation, escaped local backing, overlap and unproved bounds. Working state is
zero-initialized by the application entry, and the kernel runs once per record.

From the repository root, build a native executable or run the frozen
inputs through Psi on Linux x86-64:

```sh
sample=samples/programs/scientific/ecological_rarefaction
omega --target linux_x86_64 --build-dir build/rarefaction-native "$sample/build.omg" < /dev/null
build/rarefaction-native/omega-program < "$sample/input.txt"
omega run --target linux_x86_64 --inputs "$sample/data" --outputs build/rarefaction-psi "$sample/build.omg" < /dev/null
```

Tiny fixtures enumerate independent subsets of labeled individuals. Larger
distributions use inclusion/exclusion on species subsets. Exact inclusion
probabilities and pairwise covariance supply a third calculation of expectation
and variance. `ORACLE_SHA256` pins the pre-execution oracle. Fixtures cover
zero/full depth, singleton communities, unequal abundance, absent species,
permutation, repeated queries, total and simultaneous species/query capacity,
EOF, whitespace, and line-length limits.

The [numerical verifier](https://github.com/CathedralOS/Omega/blob/63d9f24b24780f4b9868b39c718bd2ec5da194b5/samples/cli/scientific/ecological_rarefaction/validate.py)
checks each output against the frozen bin counts, denominator and moment
pairs. It checks normalization and moments exactly and checks their
numerical values within 1e-10. The [richness bound control](controls/richness_bound/main.omg)
must reject index 13 into a 13-element array.
