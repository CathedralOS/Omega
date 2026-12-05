# Crossed gauge study (NEW014)

A complete stdin-driven crossed measurement study, with private bounded integer
algorithms and real console output. This explicitly declared sample model has two
parts, two operators, and two repeat observations per cell. The random-effects
model is `y = grand + part + operator + part:operator + repeat error`. It is an
educational method-of-moments decomposition, not a measurement-system certification.
No external numerics implementation, another sample, or another worker is used.

Input is a `2` header followed by eight single digits in `0..9` or `m` (missing),
in part/operator/repeat order, then EOF. Spaces, CR, and LF are ignored. The bound
keeps the maximum intermediate below 21,000; signed i32 arithmetic never wraps.
`1` reports insufficient replication immediately. Missing cells and partial cells
are refused rather than fed into balanced-design formulas. Other headers, invalid
bytes, extra observations, and premature EOF exit 2. Missing cells exit 3, unequal
replication exits 4, insufficient replication exits 5. Valid studies exit 0.

All report numbers are exact numerators over **32**, including sums of squares,
mean square error, signed raw component estimates and individually clamped
variance components. ANOVA degrees of freedom are 1,1,1,4, total 7. The interaction
is retained; no significance test or pooling is claimed. Gauge variance sums
repeatability, operator variance, and interaction variance. Negative raw estimates
are visible so clamping cannot hide them. Zero variation is identifiable but has
zero components; ratios requiring positive total variation are deliberately absent.

For each effect, SS is its balanced contrast squared divided by 8. Error SS is
half the sum of four paired differences squared. Components use
`error/4`, `(MSinteraction-MSerror)/2`, `(MSpart-MSinteraction)/4`, and
`(MSoperator-MSinteraction)/4`. The separate Fraction reference computes marginal
means and residual sums, and directly computes total SS. It does not use these
contrast identities.

Tolerance is **zero** for rational numerators, stdout bytes and exits. Fixtures
cover additive effects, interaction, pure interaction with negative main effects,
zero variation, translation and label/repeat permutations, and invalid input. The
closest existing sample, `arithmetic/stats_compute`, computes mean/variance of
one fixed series and a weighted sum; it has no crossed cell validation,
interaction decomposition, signed components or stdin study workflow.

On Linux x86-64, all 19 native and Psi reports matched the frozen output
bytes and exit codes, including incomplete and unbalanced studies.

From the repository root, build the Linux x86-64 executable and run the same
input under Psi. The interpreter writes its output and termination status
under the directory selected by `--outputs`.

```sh
sample=samples/programs/scientific/crossed_gauge_study
omega --target linux_x86_64 --build-dir build/crossed_gauge_study-native "$sample/build.omg"
build/crossed_gauge_study-native/omega-program < "$sample/data/interaction.stdin"
omega run --target linux_x86_64 --outputs build/crossed_gauge_study-example "$sample/build.omg" < "$sample/data/interaction.stdin"
cat build/crossed_gauge_study-example/stdout
```

Use a fresh output directory for the complete input corpus. The source
control checks the bounds of a fixed array.

```sh
omega run --target linux_x86_64 --psi-work-budget 1000000000 --inputs "$sample/data" --outputs build/crossed_gauge_study-cases "$sample/build.omg"
omega --check --target linux_x86_64 "$sample/controls/out_of_bounds/build.omg"
```

The bounds control must identify index 8 of a length-8 array.
