# Rounding the exponential on a fixed grid

This sample checks every supported input against an independent mathematical reference.
For integer indices 0 through 256, line index + 1 of [expected_stdout.txt](expected_stdout.txt)
is exp(index / 256) rounded to the nearest billionth and stored as an integer in billionths.
For example, the final line is 2718281828. The guarantee covers this grid only.

[arithmetic.omg](arithmetic.omg) evaluates the degree-16 Taylor polynomial backward using
integer arithmetic scaled by 10^15. An independent forward sum rounds each term outward.
Build checks that the interval falls strictly inside the result's rounding cell before
selecting a product. The executable also checks each term by cross-multiplication and
prints the results. Neither reads the expected output.

The upper sum counts term 16 twice. The proof machine `bounded` establishes by induction
that the denominator equals the tail numerator plus a natural remainder. With factor
equal to the index, initial gap 4352 − 2 × index, stride 256 and unit 1, the successive
ratios are index / (256 × order) starting at order 17. Multiplying the resulting bound
by term 16 covers every finite continuation. Omega checks that identity and the
rounding and term contracts separately.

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
timeout 1800 mbx xtask sample-gate --filter "$sample" --no-cache </dev/null
```

To check the reference separately, use Lean 4.36.0 and set MATHLIB to a Mathlib checkout
at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with its compiled dependencies available.

```sh
export LEAN_PATH="$(cd "$MATHLIB" && lake env printenv LEAN_PATH)"
timeout 60 lean samples/programs/verification/exponential_grid/Exponential.lean </dev/null
```

The axiom report for Grid.accurate should list propext, Classical.choice and Quot.sound.
