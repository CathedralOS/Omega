# Stage 00: Chi to Lowered Program (`chi_to_lowered_program`)

Frontend-free lowering stage under `source/subsystems/compiler/chi-to-psi/`:
- `chi_to_lowered.omg`: post-extraction finalization (`finish_extracted_lowered_program`, `finish_extracted_callable_projection`)
- `service_parents.omg` and `service_ceilings_finish.omg`: service parent closure, native-borrow/hardware reach seeding, fixed-point service ceiling propagation, and private progress derivation over frozen `LoweredProgram` tables
- `private_progress.omg` and `components/`: call-graph SCC discovery and private termination settlement
- `wave_obligations/builder.omg`: single-pass per-wave checking-table builder consumed by Stage 01 (`01_lowered-program-to-checked-program`)

Zero syntax, token, symbol-table, typed-tree, or prepared-source imports are permitted here.
