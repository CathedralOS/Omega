# qPCR standard curve

Fits ordinary unweighted least squares to Cq = intercept + slope*log10(copies).
Standards represent a calibrated amplification assay. Residuals are observed
minus fitted Cq; R² = 1 - residual sum of squares / centered Cq sum of squares.
Amplification efficiency is 10^(-1/slope)-1 (1 means ideal doubling).
Unknown copies = 10^((Cq-intercept)/slope). A nonnegative Cq measurement margin
m yields [10^((Cq+m-intercept)/slope), 10^((Cq-m-intercept)/slope)]. These intervals
condition on the fitted calibration; they omit calibration uncertainty and
biological variation and are not confidence intervals.

Input: standard count (3–8), unknown count (0–8), that many copies/Cq standard
pairs, then that many unknown Cq/margin pairs. Copies must be in [1,1e6]; Cq in
[0,50]. Whitespace separates finite signed fixed decimals (up to 320 total digits,
17 fractional digits, mandatory digit before/after a decimal point). No exponents,
NaN or infinity. Accepted input contains at most 4096 bytes, including whitespace. A single
EOF lookahead may read byte 4097 solely to reject excess input.

Output lines are `name=significand@exponent`, meaning significand*10^exponent.
This decimal scientific transport retains twelve significant fractional digits
without saturating an integer conversion for large or tiny concentrations.
Residuals and unknown groups follow input order. `extrapolated` flags a point
outside the standards' log-copy span; `interval_extrapolated` flags an interval
endpoint outside it. Boundaries include a 1e-12 log-copy-unit rounding tolerance;
this prevents inversion roundoff from labeling a fitted endpoint extrapolated.
Extrapolation is reported, not clamped.

Exit 0: completed report. Exit 10: malformed/range input. Exit 11: rank-deficient
log-copy design or nonnegative slope. Exit 12: binary64 numerical representation
limit (nonfinite fitted coefficients or required natural exponent outside
[-700,700], including efficiency above exponent 700). An exit-12 partial report
is diagnostic output, not a successful quantification.

From the repository root, the following commands exercise the bundled example
on Linux x86-64. The Psi command writes the guest's output and termination
record to a new directory.

```sh
sample=samples/programs/scientific/qpcr_standard_curve
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
omega --target linux_x86_64 --build-dir build/standard-curve-native "$sample/build.omg"
build/standard-curve-native/omega-program < "$sample/input.txt"
omega run --target linux_x86_64 --outputs build/standard-curve-psi "$sample/build.omg" < "$sample/input.txt"
```

On Linux x86-64, all 11 numerical cases matched the frozen decimal reference
and all 40 refusal cases produced the expected exit status. Native and Psi
agreed on stdout, stderr and exit status for every case. The source control
in `controls/standard_bound` separately checks that index 8 is out of bounds
for an array of length 8.

The application-private log/exp series do not
claim a full math library; reduction bounds and finite numerical limits are
explicit.
