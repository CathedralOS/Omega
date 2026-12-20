# Ordinary kriging

See [scientific validation](../README.md) for the current status of this sample’s Rust execution driver.

Predict a latent spatial field with an unknown constant mean. The declared
process covariance is `C(p,q) = variance * exp(-||p-q|| / range)` in planar
coordinate units. Observation errors are independent with common variance
`noise`, added only to the training covariance diagonal. Query uncertainty is
for the latent field, without an added target observation error.

Input consists of whitespace-separated finite decimal tokens:

```
observation_count query_count process_variance range observation_noise_variance
x y observed_value             # one row per observation
query_x query_y                 # one row per query
```

Supply 2–8 observations and 1–8 queries, positive process variance and range,
and nonnegative noise variance. The reader accepts ordinary signed decimal
notation with at most 12 digits total and 8 fractional digits per token; it
rejects exponent notation, NaN, infinity, malformed tokens, trailing records,
and streams reaching the 2048-byte cap. Comments are not part of the protocol.
All records and EOF are required. The sample never waits for unbounded input
in its validation runs.

Each query emits a `query` row containing prediction, latent variance,
componentwise scaled system residual, and absolute unbiasedness residual;
its following `weights` row follows input observation order. Numeric tokens
are decimal scientific values with sixteen significant digits. The initial
`status` line identifies successful ordinary kriging. Exit 0 is success,
64 is invalid input, and 2 reports `status singular-system`: a normalized
augmented-system pivot has magnitude at most 1e-12. This last status includes
numerically unresolved nearly singular systems; no jitter or pseudoinverse
silently replaces the declared model.

The solver divides covariance by process variance and solves

```
[K / variance    1] [w     ] = [c / variance]
[1^T             0] [lambda]   [1           ]
prediction = w^T observed_values
latent_variance = variance * (1 - w^T (c / variance) - lambda)
```

Partial-pivot Gauss–Jordan elimination handles the indefinite mean constraint.
A residual is recomputed from the untouched training matrix and cross vector,
not from the eliminated matrix. Its componentwise denominator is
`1 + sum(abs(K_ij / variance * w_j)) + abs(lambda) + abs(c_i / variance)`;
the reported system residual is the maximum over training rows. The last
unbiasedness row is reported separately as `abs(sum(w)-1)`.

The local exponential routine reduces its nonnegative argument to at most
1/8, evaluates sixteen Taylor terms, and repeatedly squares. Arguments above
64 return zero (absolute covariance-correlation error below 1.7e-28). It does
not change the declared exponential model at the acceptance precision.

From the repository root, activate the host's normal development setup, build
an optimized producer, and retain its Cargo JSON artifacts:

```
mbx build --release -p omega --message-format=json > build/w2-24/cargo.json
omega packages update --project samples/cli/scientific/ordinary_kriging --target linux_x86_64
# Resolve the exact generated package-policy choices before execution.
omega run samples/cli/scientific/ordinary_kriging/build.omg < samples/cli/scientific/ordinary_kriging/data/planar.stdin
```

Exit agreement alone cannot pass. Before execution, the sponsor records the retained host
roster and refuses operations outside Console input/output/exit and pure numeric
realization. It supplies no clock or filesystem authority. Native runs have a 30-second
limit; the sponsor has a 100-million-work budget per case and the whole observer
invocation has a 30-minute wall-clock limit. Declines, work-budget exhaustion, partial
execution, wrong refusal identities, and nonfinite output fail.

The Omega solver uses normalized covariance and Gauss–Jordan, providing a
distinct derivation. Acceptance requires weights/predictions/variances within
1e-7, weight sums within 1e-9, and scaled residuals at most 1e-9. Validation
also reconstructs latent mean-square error and tests permutation/translation
invariance, noiseless interpolation, noisy duplicates, maximum dimensions, far
queries, EOF/whitespace variants, singular duplicates, and malformed input.

`controls/covariance_index` is a source-invalid fixed covariance index (64 for an
array of extent 64). It must reject for its bounds obligation, never for package
policy or custody.

### Check the two-point example

From the repository root, build the Omega transcript verifier and the sample.
Capture both cases with Psi, then pass the published native executable and
the new Psi output directory to the validation driver. On Linux x86-64:

```sh
omega build tests/support/kriging_two_point/build.omg
omega build --build-dir build/kriging-native samples/cli/scientific/ordinary_kriging/build.omg
omega run --input samples/cli/scientific/ordinary_kriging/data/empty.stdin --input samples/cli/scientific/ordinary_kriging/data/two_point.stdin --outputs build/kriging-psi samples/cli/scientific/ordinary_kriging/build.omg
omega build --build-dir build/kriging-check samples/programs/scientific/ordinary_kriging/validation/check_two_point/build.omg
build/kriging-check/omega-program build/kriging-native/omega-program build/kriging-psi
```

The driver compares the raw native and Psi stdout bytes and checks each exit
and stderr. It feeds the shared stdout for each case to the Omega verifier,
which checks the status line, query and weight rows, and the inclusive bound
of 1e-9 on each reported residual. Residuals accept signed decimal notation
with an optional decimal point and `e` or `E` exponent. Numeric rows accept
spaces or tabs between fields and LF or CRLF between rows. The verifier forwards the original prediction, variance and weight
tokens for the driver's 80-digit Decimal comparisons. Pass
`--checker <executable>` if the verifier was published elsewhere.

`build/kriging-check/omega-program --check-oracle`
cross-checks the analytic solution against the frozen values independently.
