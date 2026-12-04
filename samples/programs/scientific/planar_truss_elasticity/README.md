# Planar truss elasticity (W2-07)

See [scientific validation](../README.md) for the current status of this sample’s Rust execution driver.

A bounded, small-displacement, linear-elastic planar truss solver. Axial bars
carry tension and compression; joints have no bending stiffness. The model uses
consistent arbitrary units, zero prescribed displacement, and positive EA.
This is an educational numerical sample, not a qualified structural design tool.

Input is EOF-terminated ASCII signed decimal integers, with spaces, tabs, CR or
LF between tokens. A leading minus is allowed; plus, decimal points, exponents,
NaN, infinity and other text are refused. Maximum token magnitude is 1000000,
maximum seven digits, maximum 4095 bytes, and maximum 98 tokens. Numeric inputs
are integers in the chosen units; fractional geometry/material/load syntax is
outside this sample's published interface.

```text
node_count bar_count
# node_count rows: x y fixed_x fixed_y force_x force_y
# bar_count rows: first_node second_node EA
```

There must be 2–8 nodes and 0–16 bars. Coordinates and forces are in [-1000,1000],
flags are 0 or 1, indices are zero-based and refer to existing nodes, and EA is
1–1000000. Bars with coincident endpoints or zero length are refused, including
self-bars. The stream must contain exactly the fields specified by the counts.
The `#` annotations above are explanatory, not supported input comments.

`domain/solver.omg` assembles each element as `(EA/L) d d^T`, with
`d=(-cos(theta),-sin(theta),cos(theta),sin(theta))`. Fixed coordinates and unused
capacity are eliminated with zero displacement. Gaussian elimination on the
symmetric positive-definite free stiffness uses a scale-relative pivot test;
there is no stabilization or invented solution for mechanisms. A pivot no larger
than 1e-12 times the largest constrained matrix entry refuses a mechanism or
numerically unresolved structure, even with zero load. This conservative test is
not a proof of a condition-number bound.

The output contains decimal numbers with twelve fractional digits, truncated
toward zero. Integer and fractional portions are emitted separately so large
energy/work values do not overflow a scaled i64. Output magnitude must be below
1e12; nonfinite or larger output refuses with exit 66. Rows are:

- `N,index,ux,uy,reaction_x,reaction_y` for each node. A free coordinate has zero
  support reaction. Fixed-coordinate reactions include loads applied at supports.
- `B,index,extension,force` for each bar. Positive force and extension mean tension.
- `S,strain_energy,external_work,max_nodal_equilibrium_residual,balance_x,balance_y,moment`.
  External work is `F^T u`, so linear-elastic equilibrium requires twice the
  strain energy to equal that work. Balance includes applied forces plus reactions;
  moment is about the coordinate origin. Nodal residual is the maximum absolute
  component of `K u - F - R`.

Exit 0 means solved; 64 reports invalid input or geometry; 65 reports a mechanism
or unresolved stiffness; 66 reports a numerical output outside the published
range. Invalid data never produces a successful result row.

The 37-case oracle was frozen before application execution. Its SHA-256 is
`92d5871f34cb91e4035ef2a4abdb3a586d66e67d6a4ca2a4cbeafb218f91b9d6`. Thirteen original
successes plus CRLF cover analytic axial-bar and 3-4-5 triangle cases, compression,
horizontal loads, an asymmetric eight-node/sixteen-bar dense system,
reordered/reversed bars and nodes, 90-degree rotation with transformed loads/support
flags, unloaded stable geometry, unloaded mechanisms, all-fixed structures, support
loads and stiffness/load scales. Refusals exercise dimensions, indices, flags, EA,
zero length, nonfinite spelling, malformed and bounded input.

Qualification compares displacement, reaction, extension and bar force with
1e-7 relative tolerance plus 2e-12 times the larger of one and the family's
reference scale. It separately reconstructs nodal equilibrium from emitted bar
forces; both reported and reconstructed residuals must be at most 1e-8 times
the larger of one and the maximum applied load component. Force and moment
balances, support displacement, extension/force consistency, strain energy,
external work and `2U=F^T u` are checked from the actual emitted values.
The constitutive reconstruction propagates endpoint decimal-emission error
through EA/L; the frozen force comparisons and equilibrium thresholds remain
unchanged. The energy/work identity must agree within 1e-8 times the larger of
one, work and twice the energy.

From the repository root, build and run the axial-bar case on Linux x86-64.
The native program and Psi should produce the same displacement and bar force.

```sh
sample=samples/programs/scientific/planar_truss_elasticity
out=$(mktemp -d)
omega --target linux_x86_64 --build-dir "$out/native" "$sample/build.omg"
"$out/native/omega-program" < "$sample/data/bar.txt" > "$out/bar.native"
omega run --target linux_x86_64 --psi-work-budget 100000000 --input "$sample/data/bar.txt" --outputs "$out/psi" "$sample/build.omg"
cmp "$out/bar.native" "$out/psi/bar.stdout"
cat "$out/psi/results.tsv"
```

The Psi batch records `exit` and `0` for `bar`. To capture all 37 cases in
one compilation, repeat `--input` for every `.txt` file under `data/` and
choose a fresh output directory. Each input gets its own work budget.

The source-invalid control reads `displacement[16]` from a 16-element array.
The checker reports the index and the array length at the read.

```sh
omega --check --target linux_x86_64 "$sample/controls/invalid_displacement/main.omg"
```

Generated locks, native programs, review records and execution captures stay in
ignored `build/` or other repository-ignored paths. Frozen inputs and independent
oracles are committed. Acceptance observations identify their exact compiler,
source/oracle identities, target, host, commands and any unresolved gate.

Maximum reconstructed residual is 2.061e-13 of load scale; maximum energy/work
defect is 1.001e-12. Both sample source/native gates also include the
intended-invalid control.
