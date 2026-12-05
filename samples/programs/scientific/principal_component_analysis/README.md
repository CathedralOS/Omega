# Principal component analysis

See [scientific validation](../README.md) for the current status of this sample’s Rust execution driver.

This complete stdin application calculates PCA for 3–16 observations and 2–4
features. `build.omg` binds entries for Linux, Windows and macOS on x86-64 and
arm64. The numerical results below were checked on Linux x86-64.

Input is whitespace-separated ASCII: `mode observations features`, followed by
exactly `observations * features` finite decimal measurements in row-major order.
Mode `0` uses covariance; mode `1` uses correlation. For example:

```text
0 5 3
2 1 5
4 3 2
1 4 3
5 2 7
3 6 4
```

The reader consumes at most 4096 bytes, 67 tokens and 64 bytes per token. Decimal
syntax permits a leading sign, a decimal point and a signed `e`/`E` exponent with
absolute exponent at most 1000; it requires mantissa and exponent digits.
Empty, truncated, extra, malformed, nonfinite and out-of-dimension inputs refuse
with exit 64 and `error invalid input`. Correlation refuses constant features
with exit 65. Covariance accepts constant features and rank deficiency, including
an entirely zero matrix. Intermediate nonfinite covariance or failed numerical
qualification refuses with exit 66. Finiteness alone does not guarantee that
covariance products are representable in binary64.

Output includes feature means, unbiased sample covariance (denominator `n-1`),
the matrix analyzed, decreasing eigenvalues, explained variance fractions,
eigenvectors as columns, row-major principal scores, maximum absolute
reconstruction error in centered analysis units, relative eigen-residual and
orthogonality error. Arrays contain only active dimensions, flattened by row.
Numbers use scientific notation with twelve digits after the decimal point.
In correlation mode, scores use centered measurements divided by their sample
standard deviations; reconstruct original units using those deviations and means.
Zero total variance produces zero explained fractions.

The implementation uses 40 cyclic Jacobi sweeps of the symmetric matrix and
checks the maximum entry residual relative to the leading eigenvalue and the
maximum entry orthogonality error against `1e-8`. Zero eigenvalues are valid.
Signs and rotations within a repeated eigenspace are not unique. Scores are
checked against centered data times the actual emitted basis; reconstruction
is checked in original measurement units. These checks run on captured
numerical output, independently of exit parity.

From the repository root, compile the native executable and run the same
frozen inputs through Psi. Choose a fresh output directory for the Psi run.

```sh
pca=samples/programs/scientific/principal_component_analysis
omega --check --target linux_x86_64 "$pca/main.omg" < /dev/null
omega --target linux_x86_64 --build-dir build/pca-native "$pca/build.omg" < /dev/null
build/pca-native/omega-program < "$pca/input.txt"
omega run --target linux_x86_64 --inputs "$pca/data" --outputs build/pca-psi "$pca/build.omg" < /dev/null
```

The [frozen oracle](validation/frozen.json) contains the independent NumPy SVD
results and input hashes. Its 15 valid cases cover both modes, translation,
column permutation, rank deficiency, zero covariance, repeated eigenvalues,
minimum and maximum dimensions, and small and large scales. Another 19 inputs
check malformed data, dimensions, byte and token limits, constant columns and
numerical range errors. The [numerical verifier](https://github.com/CathedralOS/Omega/blob/63d9f24b24780f4b9868b39c718bd2ec5da194b5/samples/cli/scientific/principal_component_analysis/validation/verify.py)
checks the reported basis and reconstruction against the frozen values.
The [feature bound control](controls/feature_bound/main.omg) must reject index
4 into a four-element array during source checking.
