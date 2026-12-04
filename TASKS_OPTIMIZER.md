# Optimizer tasks

> [!CAUTION]
> **Parked.** Do not claim, start, or reopen any item on this board without explicit owner permission. Native correctness work that a program needs stays on [TASKS.md](TASKS.md).

This board tracks compiler throughput and generated-code optimization work once the owner reopens it. Follow [AGENTS.md](AGENTS.md) and the [sample loop](AGENTS.md#the-sample-loop) when executing items here: start from a measured workload, prove semantic equivalence independently on native and Psi, and delete a completed item outright rather than keeping history prose.

Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs) and structural defects in [OWNER_CODE_CONCERNS.md](OWNER_CODE_CONCERNS.md). The normative selection and promotion contract lives in [optimizations.md](wiki/spec/build/optimizations.md), and the current experimental rule table lives in [rules.md](source-rust/subsystems/compiler/foundation/optimization-selections/rules.md).

**Rules of this board:**
- **Measure first, with real inputs.** Judge compiler-throughput work with the pure-Omega [tools/bench](tools/bench/README.md) `suite/v1` runner (`--timings-tsv` + paired `diff`), and judge generated-code work with runtime-input programs that check their output on both native and Psi. Never claim a speedup from constant-folded micro-snippets or unverified skips.
- **General mechanisms over peephole combinatorics.** Prefer general algebraic, dataflow, allocation, and memory passes over per-opcode micro-rules. Select rules by exact name; never add `O1`/`O2`/`O3`, `debug`/`release`, or broad alias bundles.
- **No silent soundness trade-offs.** Every rewrite reads checked semantic, proof, ownership, loan, effect, and target facts in-process; it never invents aliasing assumptions, drops obligations, or weakens checks.

## Compiler throughput

Measured by [tools/bench](tools/bench/README.md) (`suite/v1`) using a release-profile `omega` binary. Each change reports paired `diff` output showing whether wall time dropped because a stage processed the same input faster (`SLOWER RATE` vs. faster `input_units/s`) or because an upstream stage stopped emitting redundant IR (`MORE INPUT`).

- **COMPILER-STAGE-THROUGHPUT.** Raise sustained stage throughput (`input_units/s`) and lower peak RSS on the hot `suite/v1` stages (`Psi 06` checking, `Psi 03` typing, `Psi 05` lowering, `Psi 02` resolution, and `Native 05–08` selection/allocation) across `compiler_snapshot`, `filesystem`, `numerical`, `proof_heavy`, `generics_heavy`, and `codegen_heavy`.
  - Pair every change against a clean baseline on the same host with `tools/bench` `run` + `diff`, keeping `floor` fixed overhead visible and verifying every workload still passes its check/run oracle.

- **COMPILER-SCALING-LINEARITY.** Keep `scale_files` (single file vs. 4 and 16 files) and `scale_joins` (1×, 4×, and 16× live values across control-flow joins) near linear per stage in [tools/bench](tools/bench/README.md).
  - Eliminate any superlinear stage cliff (`> 5×` wall-time growth on a `4×` input increase) without weakening proof discharge, loan tracking, or module checks.

## Generated code quality

Measured on runtime-input Omega programs across hosted `x86_64` and `aarch64` targets, comparing native and Psi outputs alongside emitted code size and runtime wall time.

- **CONSOLIDATE-SELECTED-REWRITES.** Collapse the 25 narrow `SelectedIncoming*` micro-peepholes in [rules.md](source-rust/subsystems/compiler/foundation/optimization-selections/rules.md) into general algebraic simplification, addressing-mode folding, and copy/load forwarding passes in [06_selected-instructions-to-selected-instructions](source-rust/subsystems/compiler/psi-to-native/pipeline/06_selected-instructions-to-selected-instructions/README.md).
  - Support x86-64 and AArch64 uniformly so rules stop failing on half the targets (see [unimplemented_native_optimizations.rs](source-rust/application/tests/native/optimizations/unimplemented_native_optimizations.rs)). Keep each surviving rule exact-named, observable in emitted code when selected, and byte-identical to unoptimized output when disabled.

- **REGISTER-ALLOCATION-AND-SPILLING.** Improve register-pressure recovery and live-range splitting in [07_selected-instructions-to-register-homes](source-rust/subsystems/compiler/psi-to-native/pipeline/07_selected-instructions-to-register-homes/README.md) ([runtime_spill_and_split.rs](source-rust/subsystems/compiler/psi-to-native/pipeline/07_selected-instructions-to-register-homes/src/allocation/recovery/runtime_spill_and_split/runtime_spill_and_split.rs)).
  - Add pressure-chosen split points, vector/SIMD register-class spill support, and spill-frame stack-demand accounting for external (non-hosted) entry points so hot loops spill less and insufficient stack supply still rejects before execution.

- **INLINING-AND-AGGREGATE-ELIMINATION.** Extend [call_inlining](source-rust/subsystems/compiler/psi-to-native/pipeline/06_selected-instructions-to-selected-instructions/src/selected_rewrites/call_inlining/call_inlining.rs) with bounded inlining and scalar replacement / aggregate-copy elimination so idiomatic Omega records, slices, and views stay in registers instead of copying through stack frames.
  - Preserve ownership, cleanup, suspension, and effect contracts, and verify identical observable output with the rule disabled.

- **LOAN-AND-PROOF-DRIVEN-MEMORY-OPTS.** Implement exclusivity-backed dead-store elimination, cross-block store-to-load forwarding, general loop-invariant code motion (LICM), and proof-backed check elision using Omega's checked [loan](wiki/spec/terminal-psi/loans.md) and fact metadata.
  - Prove non-overlap from actual loan and backing facts rather than assuming distinct places are disjoint; cover reborrows, field projections, intervening calls/effects, placed accesses, and partial overlaps with positive and negative controls.

- **BOUNDED-ACTIVATION-FRAME-LAYOUT.** Place bounded runtime activation claims ([activation_storage.md](wiki/spec/resources/activation_storage.md)) in native frames with disjoint offsets for co-live claims, reuse for mutually exclusive claims, and authored-bound stack demand under [stack demand and backing](wiki/spec/resources/storage.md#stack-demand-and-backing).
  - Verify native access and release across hosted targets and confirm over-bound runtime commitments fail cleanly rather than clamping or trapping.

## Verification and rollout

- **RUNTIME-CODEGEN-BENCHMARKS.** Add a small, frozen set of runtime-input Omega kernels (numerical, memory/aggregate, call-heavy, and SIMD) runnable alongside [tools/bench](tools/bench/README.md) so generated-code optimizations are gated by paired runtime wall time, code size, and native/Psi agreement on matching hosts.

- **EXACT-RULE-PROMOTION.** Promote general, proven optimization rules out of `Experimental` under [release rollback and promotion](wiki/spec/build/optimizations.md#release-rollback-and-promotion).
  - Every promoted rule requires reviewed semantic, native/Psi differential, determinism, rollback (`--disable-optimization <ExactName>`), compile-time, code-size, and runtime evidence across hosted targets, plus explicit owner approval. Keep every rule opt-in until approved; never add an implicit default bundle.
