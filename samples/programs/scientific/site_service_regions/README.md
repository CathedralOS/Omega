# Bounded site service regions (ADD12)

This complete Omega console application constructs the clipped Euclidean Voronoi
partition of a supplied strictly convex counterclockwise boundary. Each site owns
its nearest-point cell. It emits cell vertices in boundary order, cell areas,
positive-length shared-edge adjacency, nearest-site checks and the partition area.
All numeric algorithms and storage are private to this application. Its only
product dependency is the repository's existing standard console provider.

Input is whitespace-separated signed decimal integers: boundary vertex count
(3–12), that many `x y` pairs, site count (1–8), then site `x y` pairs. Coordinates
must be in [-100,100]. Sites must be distinct and inside or on the boundary.
Malformed, truncated, extra, nonconvex, clockwise, collinear and out-of-range
inputs print `INVALID_INPUT` and exit 64. Successful output exits 0. A capacity or
geometry consistency failure prints `PARTITION_FAILED` and exits 70. There is no
interactive pause and EOF ends the supplied input.

Clipping uses ordinary IEEE f64 arithmetic and the exact closed predicate
`a*x+b*y <= c`. A convex 12-edge polygon clipped by seven lines has at most 19 distinct
vertices; invocation-private capacity is 32 vertices per cell and eight cells.
Coincident clipping endpoints may repeat in the output. Adjacency ignores zero
length edges and excludes self relationships. Ties belong to both cell closures;
a vertex-only contact is not adjacency. No runtime geometry is replaced with
fixture constants. Internal distance-squared and area-partition tolerances are
1e-6; positive edge length-squared must exceed 1e-12. Output integers represent
micro-units (1,000,000 per coordinate or area unit), rounded away from zero at
half units. Quantization affects presentation only.

## Independent expected results

`data/expected.json` was frozen before the first Omega execution, SHA-256
`d7f9565bd692122304bbb18814334fccbe560ba1e019047daa78b03eda82e6b2`. The frozen
output tolerances are 2e-6 coordinates, 4e-6 cell areas, 2e-5 squared distances
and 2e-5 partition area. Do not regenerate the frozen oracle in a validation run.

Eight variants include the exact vertical bisector (two 50-unit cells), diagonal
bisector (two 50-unit triangles), four quadrants (four 25-unit cells with only
edge neighbors), triangular boundary (25, 23.5, 23.5), nonrectangular translated
pentagon, uneven collinear sites, a single site and eight sites including four
boundary corners. Fourteen runtime invalid controls exercise distinct input and
geometry failures. `invalid/negative_quota.omg` is a separate complete source program
whose negative constrained quota must be rejected by the compiler. Its explicit
source filename keeps this rejection control out of the positive sample sweep;
the application harness always checks it separately.

## Reproduction

From the repository root on Linux x86-64, run the full sample gate for the
partition and its invalid quota control. The positive project reads `input.txt`,
the frozen two-site split. The negative must fail at the constraint on `quota`.

```sh
project=samples/programs/scientific/site_service_regions
./target/release/xtask sample-gate --target linux_x86_64 --no-cache --jobs 1 --exact \
  --filter "$project,$project/invalid"
```

To run the same input manually, use the compiler and library from the same
checkout. Prepare the bundled system package first.

```sh
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
omega packages update --project "$project" --target linux_x86_64
```

If the update requests review, record each decision in the review document and
run `omega packages update --resume --project "$project"`. Then check the source,
build the native application and run the same Build entry with Psi.

```sh
omega --check --target linux_x86_64 "$project/main.omg"
omega build --target linux_x86_64 "$project/build.omg"
omega run --target linux_x86_64 "$project/build.omg" < "$project/data/split.txt"
omega --check --target linux_x86_64 "$project/invalid/negative_quota.omg"
```

Run the published native executable with the same input. Both native and Psi
should exit 0 and report two cells of area 50 each. The separate quota check
should exit 1 with the diagnostic in `invalid/expected.txt`.

## Semantic overlap review

At fetched main `eac95f5bc8ef4123fd7815bafe188df2a6f71a07`, `samples/` has
scalar `vector_distance`, `stats_compute`, `particle_sim` and `grid_walk` workflows
but no Voronoi, polygon clipping, nearest-neighbor prediction or operating-envelope
sample. The assigned earlier-wave nearest-neighbor and admitted-envelope work
returns a query result or one feasible region. ADD12 constructs the entire spatial
partition with all per-site polygons, global area accounting and adjacency.
It neither imports those candidates nor relies on the in-progress numerics library.
