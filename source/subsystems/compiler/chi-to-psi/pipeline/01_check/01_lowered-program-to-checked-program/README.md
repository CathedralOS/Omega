# Checking lowered programs

Stage 06 accepts only a frozen [lowered program](../../../representations/lowered-program/lowered_program_ir.omg) (`@LoweredProgram`) and a mutable [checked verdict](../../../representations/checked-program/checked_program_verdict.omg) (`@mutable CheckedProgramVerdict`). The checked representation consists of the frozen lowered program paired with its checked verdict so Stage 07 borrows both rows directly without copying the program.

Start at [check_lowered.omg](check_lowered.omg), which delegates single-program, streaming-wave, and per-body diagnostic checking to the unified single-path symbolic prover in [discharge/](discharge/).

## Package structure (10 Rust-parity subsystems)

- [`calls/`](calls/): call contracts, external provider ceilings, machine inputs, nominal calls, refinement, static contracts, and captured-contract arrivals
- [`control_flow/`](control_flow/): CFG construction, dominance/RPO/cyclic-block detection, loop/join fixed-point inference ([`joins/`](control_flow/joins/)), recursive ranking, and sync-retry termination
- [`discharge/`](discharge/): unified single-path per-machine coordinator ([`machine.omg`](discharge/machine.omg)), streaming multi-wave session ([`discharge.omg`](discharge/discharge.omg)), CFG/dominator/knowledge preparation ([`preparation.omg`](discharge/preparation.omg)), loan/cleanup/window phase ([`loan_phase.omg`](discharge/loan_phase.omg)), goal construction & discharge ([`goals_symbolic.omg`](discharge/goals_symbolic.omg)), online trail/batch verification ([`verification_symbolic.omg`](discharge/verification_symbolic.omg)), inline assembly verification ([`assembly/`](discharge/assembly/), [`assembly_checks.omg`](discharge/assembly_checks.omg), [`assembly_obligations.omg`](discharge/assembly_obligations.omg)), Pass-2 proof ledger ([`ledger.omg`](discharge/ledger.omg)), and checked semantic fact extraction ([`semantic_facts.omg`](discharge/semantic_facts.omg))
- [`effects/`](effects/): crash-route coverage, service ceilings, static reach, FX control, and GS regime validation ([`effects_check/`](effects/effects_check/))
- [`obligations/`](obligations/): independent anti-forgery minted obligation audit ([`minted.omg`](obligations/minted.omg)), formation checks ([`formation/`](obligations/formation/)), and extent checks ([`obligation_checks/`](obligations/obligation_checks/))
- [`proofs/`](proofs/): symbolic proof engine — dominator trail & prover pool ([`prove/`](proofs/prove/)), scoped known-fact preparation ([`known/`](proofs/known/)), case-splitting search ([`search/`](proofs/search/)), arithmetic bounds & linear algebra ([`arithmetic/`](proofs/arithmetic/)), ordering ([`ordering/`](proofs/ordering/)), equality & rearrangement ([`equality/`](proofs/equality/)), IEEE floats ([`floats/`](proofs/floats/)), laws ([`laws/`](proofs/laws/)), counterexample & known-bits ([`counterexample/`](proofs/counterexample/)), and proof reuse/oracle transport ([`reuse_and_oracle/`](proofs/reuse_and_oracle/))
- [`publication/`](publication/): accepted closure, pass-two proof preservation, optimization hints, and verdict publication
- [`reports/`](reports/): branch warnings, diagnostic descriptions, and check profiling
- [`storage/`](storage/): storage places, store logs, reaching-store lattice, loans & ancestry, lifecycle/affine cleanup, omission transfers, views, reads, bindings, establishment, and structural safety ([`places/`](storage/places/))
- [`verdict/`](verdict/): two-tier streaming scratch ([`symbolic_scratch.omg`](verdict/symbolic_scratch.omg)), ranked calls, Pass-2 reuse, and final verdict assembly & bridging ([`verdict_checks/`](verdict/verdict_checks/))

## From entry to verdict

`check_wave` checks the next half-open machine wave `[start..limit)` through `discharge::check_wave_symbolic`. Per-machine Tier-2 arenas are reset and high-water trimmed between machines while Tier-1 cross-wave accumulators (`CheckedCall`, ranked progress edges, machine summaries) stay O(total machines + call edges). Mid-stream verdicts always remain unadmitted (`verdict.admitted == false`).

`finish_waves` runs Tier-1 global cross-wave verification — `CheckedCall` publication, transitive unsafe-atom fixed-point ceiling enforcement, cross-wave call-graph SCC termination verification, and crash-ceiling propagation — and seals `verdict.admitted = true` only when every wave and every global check succeeds.

`diagnose_bodies` inspects every materialized machine in the active wave with isolated per-machine verdicts so a primary refusal never masks later body diagnostics.

`verify_machines_with_external_proof_session` verifies Mode A user-package and Mode B stdlib external `.psi` proof ledgers before body discharge.
