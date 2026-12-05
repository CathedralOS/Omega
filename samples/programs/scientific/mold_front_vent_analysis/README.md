# Mold front and vent analysis

This is a declared synthetic cellular sample, not a constitutive model of
industrial injection molding. It models resin occupation and air connectivity
on a closed 4×4 cavity. All cells have one volume unit. A tick is one front
advance; no viscosity, pressure, temperature, compressibility, flow rate or
physical time is inferred. Four-neighbour connectivity, impermeable walls,
instant vent evacuation and permanently trapped air are explicit assumptions.

The entire implementation is private to this namespace. It depends only on the
existing standard console/entry providers. It imports no numerics library,
other sample application, shared algorithm export or worker candidate.

## Runtime input

One line, `WWWW GGGG VVVV BB`, uses four hexadecimal digits each for walls,
gates and vents, then two decimal digits for the fill budget. Bit `4*r+c`
selects row `r`, column `c`, with the least significant bit at top left.
Upper/lowercase hex, LF, CRLF and EOF after the exact seventeen characters are
accepted. A 32-byte bounded reader rejects full buffers. No gates, intersecting
wall/gate/vent roles, budgets above sixteen, and budgets below the gate count
are invalid. Vents may be empty: this is a blocked-vent experiment. The reader
consumes one line; later lines are outside this single-case invocation.

Example: `0000 0009 F000 05` injects at both top corners, vents through the
bottom row, and supplies five cell volumes. It fills indices 0 and 3 at tick
zero, then indices 1, 2 and 4 at tick one, leaving eleven vent-connected cells.
Budget tie breaking is explicitly row-major, so index 7 waits when the budget
runs out. Invalid input prints exactly `INVALID_INPUT\n` and exits 64.

## Model and output

Gate cells fill together at tick zero and consume budget. Before any advance,
air connected to an unfilled vent is classified as vented. Other air becomes
permanently trapped. Candidates are vented cells neighbouring any resin cell.
Each round takes one snapshot of those candidates, admits as many as remaining
budget allows in ascending cell order, stamps their arrival tick, and applies
them together. This deduplicates merging fronts without counting a cell twice.
After each batch, filling a vent can disconnect and trap the remaining air.
The process ends with an empty candidate set or an exhausted budget.

`model/fill/fill.omg` implements a private sixteen-bit four-neighbour closure and
synchronous selection over a sixteen-entry arrival map. `input/parse.omg`
validates the initialized input prefix. `report/output.omg` emits:

- Arrival map: exact integer ticks, `#` walls and `.` unfilled cells.
- Final phases: resin `R`, trapped `T`, vent-connected air `A`, walls `#`.
- Every trapped connected region as a decimal bitmask and cell count, ordered
  by its lowest-index cell.
- Wall/resin/trapped/vented volumes, supplied budget, unused budget and rounds.

Every valid run checks `wall + resin + trapped + vented = 16`, complete
partition coverage, `resin = injected`, and `injected <= budget` before reporting
`OK` and exiting 0. Failure exits 70 with `INTERNAL_BALANCE_ERROR`.

## Independent expected artifacts

Expected maps and region/volume reports in `data/*.expected` were frozen before
any Omega check or execution. `validation/frozen.json` records the selected
fixtures, batches, exhaustive counts and tolerance. `validation/oracle.sha256`
pins the frozen summary. The tolerance is **zero**: every tick, mask,
count and byte must match exactly. The reference parser is only a fixture
reader; it is not an oracle for every possible input spelling. Runtime grammar
rejection is checked separately against the declared input contract and the
twelve authored invalid inputs.

The independent flood check enumerates all simple paths for every air/vent
assignment on an embedded 2×2 (256 combinations). The Linux native and Psi runs covered
all wall/gate/vent/ordinary assignments with at least one gate and budgets from
the seed count through four (619 configurations), comparing complete stdout,
empty stderr and exit 0. Ten selected fixtures add larger merging fronts,
filled/blocked vents, an enclosed air pocket, multiple trapped regions, an
exhausted partial batch, a budget equal to seed volume, and input spelling
variants. Twelve invalid runtime inputs require exact stdout and exit 64.

These are substantive extensions beyond `algorithms/maze_flood` (one static
BFS distance map), `collections/heat_grid` (coordinate accumulation),
`simulation/grid_walk` (one declared path), and `simulation/game_of_life`
(neighbour population rules). Those sources were compared before authoring.
This sample's two coupled phases, closure after vent consumption, permanent
trapping, synchronous budget cut and cell-volume balance are different semantics.

The private decimal writer uses bounded subtraction: each digit takes at most
nine reductions. Its two-digit fields are at most 16, and its five-digit region
masks are at most 65535. The fixed place-value sequence preserves leading zeroes.

## Running the model

Run the merging-front fixture from the repository root on Linux x86-64.
The program reports the arrival tick and final phase for each of the
sixteen cells, then the trapped regions and final volume balance.

```sh
sample=samples/programs/scientific/mold_front_vent_analysis
omega --target linux_x86_64 --build-dir build/mold-native "$sample/build.omg"
build/mold-native/omega-program < "$sample/data/merging.in"
omega run --target linux_x86_64 --outputs build/mold-merging "$sample/build.omg" < "$sample/data/merging.in"
cmp "$sample/data/merging.expected" build/mold-merging/stdout
```

The source control writes index 16 of a sixteen-element arrival array. Its
diagnostic must name both the out-of-range index and the extent.

```sh
omega --check --target linux_x86_64 "$sample/controls/out_of_bounds/build.omg"
```
