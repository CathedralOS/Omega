# Selected-instruction analyses

Start with the analysis that owns the result. The package in `build.omg`
registers the dataflow and vectorization suites.

- `dataflow/` computes reachability, live sets, machine effects, register writes,
  tied operands and work budgets over selected instructions.
- `auto_vectorize/` checks loop transformations and estimates their costs.
  `simd_cost.omg` supplies the target profiles and vector width model.

Register allocation uses separate packages here. `admission/` checks legality,
`live-ranges/` derives constraints and copy affinities, and `liveness-flow/`
handles register unit sets. `precolored/` checks fixed placements and splits.
`recovery/` selects recovery rules and classifies victims.
