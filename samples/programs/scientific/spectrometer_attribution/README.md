# Bounded spectrometer attribution (IND19)

This complete Omega application attributes regions in a synthetic spectrum to
an input reference-line catalog. It has no active-worker dependencies, private
package dependencies, external instruments, or services. All acquisition,
region integration, matching, and output code belongs to this directory.
`spectrometer/` separates the model, parser, integration, matching, and reporting
responsibilities; they are explicitly imported modules under the application’s `spectrometer` namespace.

Existing samples were compared before authoring: `sensor_min_max` computes
scalar extrema, `longest_run` counts repeated bytes, and the audio samples
synthesize signals. None subtracts a baseline, integrates spectral centroids,
or attributes observed regions to a supplied catalog. This sample exercises
that combined workflow with runtime data rather than renamed constants.

## Input

Supply exactly 27 whitespace-separated signed decimal integers, then EOF:

1. Sixteen intensity bins, each 0..1000.
2. Baseline intensity at bin 0 and bin 15, each 0..1000.
3. Detection threshold, 1..1000 counts.
4. Axis origin, 0..900000 milli-nanometers.
5. Bin spacing, 1..5000 milli-nanometers.
6. Additive calibration correction, -5000..5000 milli-nanometers.
7. Inclusive catalog matching tolerance, 0..5000 milli-nanometers.
8. Four reference-line coordinates, 0..1000000 milli-nanometers.

Only ASCII space, tab, CR and LF are delimiters. Minus requires a following
digit; plus signs and decimal points are rejected. Parsed magnitudes are bounded
by one million before use. Missing or extra tokens, malformed values and values
outside their field's bounds print `invalid spectrum input` and exit 2.

The baseline is the linear interpolation between the supplied endpoints.
Internally residuals, area and moments retain integer fifteenths: residual
numerator = 15*sample - baseline_start*(15-index) - baseline_end*index.
Threshold comparison uses 15*threshold. With these accepted integer inputs,
all accumulations and scaled output numerators remain below 2^53 and are exact
in f64. Centroid divides the scaled moment by the scaled area, cancelling the
factor fifteen. Output scales its exact numerator before division so exact
half-thousandth ties remain representable half-integers for rounding.
Residuals are clipped at zero. A bin is retained if its residual is greater
than or equal to threshold. Consecutive retained bins form a single region.
There is no deconvolution: overlapping components connected above threshold
remain one observed region, and ambiguous catalog results remain explicit.

For region R, area = sum(residual[i]), centroid =
sum(residual[i] * (origin + spacing*i)) / area + calibration.
This is rectangular bin integration on a uniform axis; area is measured in
counts, not physical continuous energy. Sixteen bins can form at most eight
regions. The code also reports a defensive capacity failure as exit 3.

All catalog IDs are their one-based input order. Every line within tolerance
is listed. Zero candidates means missing, one means unique, and two or more
means ambiguous. `nearest` is the minimum-distance candidate; exact ties keep
the earlier catalog ID. It is a deterministic preference, not an ambiguity
resolution. Repeated reference coordinates keep distinct IDs.

## Output and independently frozen oracle

Each report contains a region count and a row per region: inclusive bin bounds,
`area_milli` (counts times 1000), `centroid_micro` (milli-nanometers times 1000),
candidate count, preferred catalog ID, classification and all candidate IDs.
Numbers use nine decimal digits with a leading minus when needed. Numerical
output is rounded to nearest, with exact half ties away from zero.

The input fixtures, analytic rows, output oracles and numerical tolerances were
frozen in `data/oracle.json` and committed at `c4e961170c` before successful
Omega compilation or execution. Discrete results and ordinary output are exact;
area and centroid quantization have an absolute tolerance of 0.000501 counts
and milli-nanometers, respectively. Matching uses unrounded centroids. Nothing
in the application imports the reference implementation.

Hand calculations for `isolated.input`: after subtracting baseline 10+i,
bins 2..4 have weights [2,6,2], area 10, moment 5030000, centroid 503000.
Bins 10..11 have weights [4,8], area 12, moment 6128000, centroid 1532000/3.
The first region matches ID 1. The second matches IDs 2 and 3, preferring ID 2.
For overlap, weights [3,7,8,7,3] at bins 2..6 integrate to area 28 and centroid
504000, leaving three plausible reference lines rather than splitting a peak.

Twelve valid fixtures cover isolated and overlapping peaks, inclusive threshold
and tolerance boundaries, noise-only input, missing catalog lines, uncorrected
and corrected calibration, duplicate/equidistant reference lines, eight regions
including the final bin, a fractional sloping baseline, a negative calibrated
coordinate, and baseline clipping. Seventeen runtime-invalid fixtures cover
syntax, count, magnitude, and domain validation failures.

## Build and run

From this directory, use the Build that binds the hosted entry and grants its console access. The entry owns the spectrum storage. [Build](build.omg) · [Program](spectrometer/program.omg)

```sh
omega --check --target linux_x86_64 build.omg
omega run --target linux_x86_64 build.omg < data/isolated.input > isolated.stdout
cmp isolated.stdout data/isolated.expected
```

The two frozen oracles contain 32 cases. Each names the expected exit code and SHA-256 digests of its input and stdout. The three supplemental cases cover an inclusive descending-baseline threshold and positive and negative half-thousandth rounding. [Original cases](data/oracle.json) · [Supplemental cases](data/boundary_oracle.json)

Two independent controls exercise the compiler. The value-equality program reads `A` and prints `float equality: equal and unequal`. The overflow program must fail during checking at `2147483647 + 1`. [Value equality](controls/value_equality) · [Expected overflow diagnostic](../invalid_spectrometer_attribution_intended/expected.txt)

The original driver also inspected the selected floating-point equality operator in the checked product. Its source and historical verification instructions are archived. [Scientific validation](../README.md) · [Historical instructions](https://github.com/CathedralOS/Omega/blob/9da020fd50e9ea6226a628ef7cfdbc4b122189d3/samples/programs/scientific/spectrometer_attribution/README.md#build-and-run)
