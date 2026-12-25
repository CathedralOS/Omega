# Selected-instruction analyses

Start with the analysis that owns the result. The package in `build.omg`
registers the dataflow and vectorization suites.

- `dataflow/` computes reachability, live sets, machine effects, register writes,
  tied operands and work budgets over selected instructions.
- `auto_vectorize/` checks loop transformations and estimates their costs.
  `simd_cost.omg` supplies the target profiles and vector width model.
  `simd_cost/port_model.omg` accumulates Q12 execution-port pressure.
- `feature_availability.omg` runs forward must-analysis of CPU ISA features.
  `function_machine_context.omg` derives per-function register budgets and
  vector capacities from those proofs and validated target environments.
- `access_footprint.omg` resolves loop memory provenance, affine/strided offsets,
  and same/cross-iteration disjointness.

Register allocation uses separate packages here. `admission/` checks legality,
`live-ranges/` derives constraints and copy affinities, and `liveness-flow/`
handles register unit sets. `precolored/` checks fixed placements and splits.
`recovery/` selects recovery rules and classifies victims.
