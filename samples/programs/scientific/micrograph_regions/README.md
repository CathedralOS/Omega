# Bounded micrograph regions

A complete Omega command-line workflow for synthetic grayscale micrographs.
It reads an image, applies an inclusive threshold, floods foreground regions,
and emits a label image plus exact region measurements. It uses stable bundled
Console providers and private application algorithms; no external numeric package
or active worker implementation is required. These are synthetic pixels, with no
medical interpretation.

The nearest existing sample is `algorithms/maze_flood`, which computes a single
source shortest-distance map over a fixed maze. This workflow instead parses
arbitrary bounded runtime images, labels all connected components, measures each
region, supports distinct connectivity rules, and rejects malformed input.
`collections/heat_grid` demonstrates coordinate indexing but does not segment or
measure regions. `rendering/mandelbrot` generates pixels rather than analyzing
input. None provides this workflow.

Input is ASCII unsigned decimal, separated by spaces, tabs, CR or LF:

```text
width height threshold connectivity
pixel pixel ...
```

Width and height are 1 through 8, threshold and pixels are 0 through 255, and
connectivity is 4 or 8. Supply exactly width × height pixels, then EOF. Tokens
have at most three digits. Empty input, dimensions outside the bounds, unknown
connectivity, missing or excess pixels, negative values and malformed tokens
produce the documented error line and exit 2. Console I/O failures remain the
provider's Trap behavior. Valid input exits 0; an internal capacity violation
would exit 3.

Foreground means intensity >= threshold. A threshold tie is included, including
zero at threshold zero. Seeds are visited in row-major order, so component IDs
are deterministic even when connectivity changes. Zero denotes background.
A FIFO flood marks a pixel before enqueueing; each pixel enters the 64-slot
private queue at most once. Coordinates are checked before row-major conversion,
so opposite row edges cannot become neighbors. There are no heap allocations.

Output begins with an ASCII PGM (`P2`) label image, max value 64, followed by a
`regions N` report and column header. The validation tool splits actual output
into `.pgm` and `.regions.txt` artifacts. Coordinates start at zero at the upper
left, x points right, y down. Bounds are inclusive. Centroids use pixel centers
at integer coordinates and are exact unreduced fractions `sum_x/area` and
`sum_y/area`. There is no floating-point rounding or tolerance; all output bytes
are checked exactly.

`main.omg` owns the entrypoint; `domain/input.omg` owns bounded parsing and image
storage; `domain/regions.omg` owns labeling and measurement; `domain/output.omg`
owns serialization. `build.omg` binds the exact entry machine for Linux x86-64,
Linux ARM64, Windows x86-64 and macOS ARM64 using existing system providers. Only the
available Linux x86-64 executor is validated here.

From the repository root, run the emitted Linux executable and the Psi
interpreter on the same image:

```sh
sample=samples/programs/scientific/micrograph_regions
omega --target linux_x86_64 --build-dir build/micrograph-native "$sample/build.omg" < /dev/null
build/micrograph-native/omega-program < "$sample/data/synthetic4.txt"
omega run --target linux_x86_64 "$sample/build.omg" < "$sample/data/synthetic4.txt"
```

`expected/frozen.json` pins the input and stdout SHA-256 for each case.
`expected/cases.tsv` lists the expected exits. For each successful case,
the complete stream is the corresponding `.pgm` file followed by the
`.regions.txt` file.

The suite has 19 valid cases: exact synthetic grayscale images under both
connectivities, touching lobes, an empty foreground, threshold ties at 128 and
255, threshold zero, a singleton, a full 8 × 8 component, 4/8-connected
checkerboards, opposite row edges, a width-one image, and six deterministic
random variants. Twelve invalid runtime cases exercise bounds, truncation,
trailing input, lexical failures and the token limit. Reports compare every
label, area, centroid numerator/denominator and bounding-box coordinate.

The separate [invalid control](intended_invalid/control.omg) writes to
`labels[64]` in a 64-element array. Its Build selects the entry point.
Check it using `omega --check "$sample/intended_invalid/build.omg"` and
expect a bounds diagnostic naming index 64 and length 64.
