# Choosing native optimization work

A build can spend more time looking for a better instruction sequence or a
cheaper way to spill registers. The root `build.omg` chooses the work for
the whole product, including compiled dependencies. Select each rule by
name and use the normal Build report to see which rules survived rollback.

```omega
Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedBoundedExactExtraction);
Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPlacementRevisiting);
Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedExtendedSearchBudget);
Optimizations::emit_report(@mutable builder.optimizations);
```

The example keeps both existing graph strategies and raises their limits.
It makes no runtime guarantee. A search can certify the same plan, reject a
candidate or run out of work. The compiler still checks legality and keeps
the ordinary result when a better legal plan cannot be established.

## Rules and defaults

| Build name | Previous access | Effect when selected |
| --- | --- | --- |
| `SelectedBoundedExactExtraction` | Implicit for eligible priced graphs | Minimize encoded bytes for a shared graph within fixed bounds. Fall back to the ordinary legal cover. |
| `SelectedPlacementRevisiting` | Implicit after a placement repair | Revisit consumers that may now use a shared producer. Require strict byte savings and legal placement. |
| `SelectedExtendedSearchBudget` | Fixed internal limits | Raise extraction rows from 4,096 to 32,768, work from 65,536 to 524,288 and placement steps from 256 to 2,048. Retain 128 classes and 1,024 tiles. |
| `SelectedRegionLookback` | Rust `region-lookback` feature | Consider a pure producer across independent loads or address operations. Leave intervening instructions in place. |
| `SelectedReductionReassociation` | Test planner and temporary measurement patch | Reorder eligible operands of a closed unsigned word reduction into producer order. Preserve the minuend of wrapping subtraction. |
| `SelectedLoopOptimization` | Opt-in in Stage 06 (`selected_rewrites/loop_optimization`) | Target-adaptive counted-loop widening (`Contiguous32` 128-to-256 AVX2 lane pairing with overflow-free guard and odd-count tail). |
| `SelectedPressureAwareScheduling` | Same test planner | Move ready operations earlier while preserving the call sequence, expression, clobber constraints and pressure limits. |
| `AdvancedSpillRecovery` | Research frontier | Try eligible victims covering a proved shortage of register homes. |
| `RematerializationAlternatives` | Research frontier | Prioritize cheap frame addresses in an alternative recovery. |
| `SimultaneousObstructionCoverage` | Proposed extension of the single-shortage search | Try one victim list covering multiple distinct shortages over the same candidate views. |
| `LoopFusion` | Always-on in abstract lowering (Stage 00) | Fuse adjacent counted loops and tail-chained loop machines during abstract lowering. |
| `AutoVectorize` | Opt-in during instruction selection (Stage 05) | Vectorize eligible scalar loops. `SelectedPackedVectorPromotion` also checks newly exposed signed conversions when selection permits vectorization. |
| `PgoBlockLayout` | Always-on in framed fragment emission (Stage 09) | Reorder function basic blocks using profile or static loop/cold branch weights. |
| `PostAllocPeephole` | Always-on in framed fragment emission (Stage 09) | Run post-allocation fragment peepholes (redundant move/store/copy cleanup and x86-64 carry/borrow folding). |
| `SelectedScalarCleanup` | Always-on in Stage 06 (`normalize_baseline_addressing`) | Fold frame/indexed addressing modes, x86 scalar memory ALU operands, if-conversion diamonds, and scalar strength reductions before allocation. |
| `LoopLengthHoisting` | Always-on in abstract lowering (Stage 00) | Hoist invariant loop-length loads out of counted loops during abstract lowering. |
| `InvariantBlockParameterElimination` | Always-on in target-operation legalization (Stage 04) | Eliminate loop-invariant scalar block parameters during target-operation legalization. |
| `TargetTailCallOptimization` | Always-on in instruction selection (Stage 05) | Promote eligible terminal calls to direct tail calls during instruction selection. |
| `TargetInstructionFusion` | Always-on in instruction selection (Stage 05) | Fuse compare-zero branches, multiply-add, rotate-right, shifted ALU, scaled indexed loads, power-of-two multiply/divide shifts, and signed power-of-two remainder masks during instruction selection. |
| `TargetScalarCleanup` | Always-on in target lowering and instruction selection (Stages 04–05) | Fold Stage 04 immediate scalar arithmetic/shifts/bitwise/widen/compares and boolean identities, fold Stage 05 range-decided comparisons/branches and redundant masks, elide dead pure scalars, share block parameters, contract jumps, run view-descriptor LICM/GVN/forwarding/DSE/DCE/float-hoist cleanup, and forward fixed views. |
| `WasmPostLoweringOptimizations` | Always-on in Wasm lowering | Run post-lowering Wasm rotate selection, arithmetic exposure, and reduction lowering passes. |
| `InterproceduralRegisterAllocation` | Always-on in register allocation (Stage 07) | Propagate callee register-clobber summaries bottom-up across the call graph to reduce caller spill and save traffic. |
| `ColdCallLiveRangeSplitting` | Always-on in register allocation (Stage 07) | Split hot loop-carried live ranges around cold calls during runtime spill recovery. |
| `PostColoringCoalescing` | Always-on in register allocation (Stage 07) | Run post-coloring copy coalescing and caller-scratch exchange cleanup after register home assignment. |
| `TailCallTrampolineBypass` | Always-on in text placement (Stage 09) | Thread direct internal calls past pure one-instruction tail-call trampolines to their final targets during text placement. |

An empty selection runs no optional optimization passes — including Stage 06
SIMD normalization, addressing/scalar cleanup (`SelectedScalarCleanup`), graph
extraction (`aegraph`), `LoopFusion`, `AutoVectorize`, `PgoBlockLayout`, and
`PostAllocPeephole` — making Stage 06 a literal identity pass on empty
selections. Graph extraction runs only when explicitly selected via
one of `SelectedBoundedExactExtraction`, `SelectedPlacementRevisiting`,
`SelectedExtendedSearchBudget`, `SelectedRegionLookback`, or
`SelectedPackedVectorPromotion`. Naming one of the extraction/placement
strategies requests just that strategy; naming both requests both. Selecting
only lookback or the larger budget runs the graph pass with baseline
extraction and placement. Graph rules run on x86-64 and AArch64. The extended
budget applies to graph search alone. It never removes a semantic check or
sets a wall clock deadline.

## Selection Playbook (yield vs. compile cost)

Because all 76 live rules are explicit opt-in and an empty `builder.optimizations`
selection is a true zero-optimization baseline, choose rules by workload shape
and compile budget. Numbers below come from the controlled cross-host sweep
(`omega-linux` Ryzen 9 5950X @ `3f3a3218c07` and `omega-mac` Apple M4 @
`3fd3277a958`, 168/168 checksum parity across all five `runtime/v1` kernels) in
[the post-fix yield-vs-cost ledger](../../../../wiki/drafts/measurements/optimization_yield_cost_2026_12_18.md):

- **Fastest compile (empty selection, 0 rules):** Skips every optional pass and
  keeps Stage 06 a literal identity pass. Use for edit-compile-test loops and
  small utilities.
- **Recommended release preset (`full_native_opt`, no Psi re-check tax):**
  Enable `TargetScalarCleanup`, `SelectedScalarCleanup`,
  `SelectedAcyclicCallInlining`, `SelectedPackedVectorPromotion`,
  `SelectedBoundedExactExtraction`, `SelectedPlacementRevisiting`,
  `InterproceduralRegisterAllocation`, `ColdCallLiveRangeSplitting`,
  `PostColoringCoalescing`, `PgoBlockLayout`, and `PostAllocPeephole` (plus
  `TailCallTrampolineBypass` and the x86 branch passes on x86-64). Delivers
  **4.85×** (`-79.4%`) on x86-64 and **16.1×** (`-93.8%`) on ARM64 for
  `omega_lexer` with **`-39%` to `-44%`** smaller code, **26×–35×** on `simd`,
  and **3.1×–5.0×** on `aggregate_memory`.
- **Smallest high-yield core (2 rules):** Pair `SelectedAcyclicCallInlining`
  with `SelectedPackedVectorPromotion`. Avoid `SelectedAcyclicCallInlining`
  alone on numerical ARM64 kernels (`+52.3%` regression and `+10% to +26%` code
  growth); paired, they cut `omega_lexer` runtime `-76.9%` (x86) / `-94.6%`
  (ARM64) and `simd` `-95.8%` / `-93.8%` while shrinking `omega_lexer` code
  `-30%` to `-38%`.
- **Low-cost register, cleanup, and layout wins:**
  - `InterproceduralRegisterAllocation` + `ColdCallLiveRangeSplitting` +
    `PostColoringCoalescing` (`alloc_opt`): `-19%` to `-50%` runtime across
    kernels while *reducing* ARM64 `N04–07` compile time (`195 -> 115 ms` on
    `omega_lexer`).
  - `TargetScalarCleanup` and `SelectedScalarCleanup`: `-34%` to `-52%` runtime
    and `-20%` to `-25%` code size on `omega_lexer`.
  - `PgoBlockLayout` + `PostAllocPeephole` (plus x86 branch passes on x86-64):
    `-54.1%` runtime and `-19.1%` binary size on x86-64 `omega_lexer`, and
    `-20%` to `-47%` across ARM64 kernels.
- **Shared-DAG arithmetic & code density (`aegraph`):** Add
  `SelectedBoundedExactExtraction` and `SelectedPlacementRevisiting` (optionally
  `SelectedRegionLookback`). Alone on `omega_lexer`, `aegraph` cuts runtime
  `-60.2%` (x86-64) / `-36.7%` (ARM64) and shrinks code `-19%` on both hosts.
- **Selective / high-cost families (use with care):**
  - `Psi` rules (`psi_all`) add a Stage 06 (`Product/judge`) re-check tax
    (`173 -> 382 ms` on x86 `omega_lexer`; `23 s -> 59 s` wall on M4) with
    limited gain on `omega_lexer` (`-8.2%` ARM64, within noise) compared to the
    native pipeline.
  - `PreAllocation` (`pre_alloc`, 10 rules) adds `3–6×` `N04–07` compile time on
    small kernels and currently refuses `omega_lexer` (`64,000,057 > 64,000,000`
    validation step budget on ARM64; exit 1 on Linux x86-64).
  - `SelectedReductionReassociation`, `SelectedPressureAwareScheduling`, and
    spill-recovery frontier rules (`AdvancedSpillRecovery`,
    `RematerializationAlternatives`, `SimultaneousObstructionCoverage`) target
    spill-bound kernels; on x86-64, recovery rules can trigger an emitted-cost
    comparison pass.

The reduction passes run in reassociation then scheduling order. Each pass
admits at most 256 candidates and 64 commits, subject to the existing Build
work budget. It checks only single-block direct-call reductions with 2–128
calls, at most 1,024 instructions and at most 4,096 instructions plus
registers. The independent certificate runs before renumbering. A ready
schedule alone may leave a reduction waiting for its last operand.

The three frontier recovery rules (`AdvancedSpillRecovery`,
`RematerializationAlternatives`, and `SimultaneousObstructionCoverage`) and the
three allocator optimization rules (`InterproceduralRegisterAllocation`,
`ColdCallLiveRangeSplitting`, and `PostColoringCoalescing`) compose with each
other. The two older specialized recovery procedures require exclusive
selection. The search considers at
most eight failures, 64 peers, 2,048 registers and 32,768 interference edges.
A clique supplies evidence of a shortage. It never authorizes a register
assignment. For simultaneous coverage, the next eligible victim covers the
most still-unsatisfied cliques, with ties resolved by peer index. At most
eight victims are proposed. The allocator compares the ordinary recovery and
up to three distinct alternatives using selected spill transfer bytes, then
instruction count. Unscored trials and ties cannot displace a completed
ordinary result. Every winner goes through normal allocation validation.

For x86-64 native image builds within an execution budget, selecting any
of these three searches also enables a second comparison. The driver can
run up to two extra native compilations. It measures the first finalist
after scheduling and branch patching, then measures ordinary recovery for
machines with a scored alternative. Only complete, unambiguous pairs can
override the first choice. An equal emitted score favors ordinary recovery.
Compilation without a budget or a failed probe retains the original search.
The driver publishes the candidate image directly when no machine needs
ordinary recovery. This takes one native compilation without a scored
finalist and two when the emitted comparison keeps the candidate. It
publishes that image's scalar receipts, stage timings and optimization
events once. An ordinary win on any machine still requires a fresh
compilation with the per-machine decisions. Correspondence audits and
allocation CSV captures also keep the separate final compilation.
Discarded trials never supply receipts or optimization events.

The estimated cost per block is four units per nonempty instruction span,
two more per decoded load, four more per decoded store and one per cycle
of the longest register dependency chain. Unknown spans serialize the
estimate. A span can contain several hardware instructions. These are
relative costs, not hardware counters. The layout profile supplies incoming
edge counts when present, capped at one million per block. Otherwise the
layout pass's loop, normal and cold weights apply. Enable the optimization
report to see both sets of weighted counts and the decision for each machine.

On x86-64 the post-allocation pass also folds adjacent materialized carry
and borrow operations into ADC and SBB when the overwritten registers and
flags are dead. The selected acyclic inliner accepts the fixed scratch input
used for an indirect wide result, with matching copy provenance in the
validator. Two-limb 128-bit shifts use straight-line operations after count
validation or reduction. The ordinary inline limits still apply.

Within a selected block, 128-bit SSA definitions retain their low and high
virtual registers for later arithmetic. A slot remains available for calls,
edges and operations that require an address. The packed promotion pass may
remove unused stores to 16-byte wide scalar slots after its pointer escape
checks. This does not guarantee physical register residency under pressure.

The x86-64 multiply-high forms define both product halves. The four-operand
form keeps the native result order, low in RAX and high in RDX. Both wide
arithmetic and constant division consume the high half from operand 3.
The three-operand AArch64 form still writes high to operand 2.
A signed 64-bit product suffices for two known sign extensions. General
products still need the low-word unsigned product and cross terms modulo
2^128. Only a proven zero extension permits dropping its cross term.
The carry fold can cross independent spill traffic within a bounded search
when flags and the carry value are preserved. For adjacent high sums with
a separate intermediate register, the fold targets the final destination
when the intermediate and carry are dead. Other cases retain the
materialized comparison.

## Research inventory and evidence

The [exact catalog](../foundation/optimization-selections/rules.md) lists the
existing Psi, target-operation, selected-lowering, pre-allocation, recovery
and layout names. The [post-allocation executor](pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/post_allocation/optimization.rs)
implements `X86SelectXorZeroI64Materialization` on x86-64. Every entry in the
catalog has an active executor (the eight historical `No executor` names were
retired). The [Psi promotion evidence](../../../../wiki/drafts/measurements/optimizer_promotion_evidence.md)
describes the already selectable source rules. This change uses a wider
internal selection mask and changes no promotion level.

| Research source | Where it can be used |
| --- | --- |
| [Exact extraction](pipeline/01_select/02_selected-instructions-to-selected-instructions/src/aegraph/README.md), revision `02850b5c66b1`, [placement](pipeline/01_select/02_selected-instructions-to-selected-instructions/src/aegraph/measurements/placement_measurements.md), [region boundaries](pipeline/01_select/02_selected-instructions-to-selected-instructions/src/aegraph/measurements/region_measurements.md) | The four graph choices above use the production extractor and scheduler. The older exhaustive oracle, NOLTIS comparisons, joint cost experiments, byte traces, `dag-profile` and `dag-bytes` verify or measure choices. They supply no independently admitted replacement emitter. |
| [Pressure study](../../../../wiki/drafts/designs/pressure_order.md), test implementation `0fc4a3f72ca5` and temporary adapter `bace1d92a0da` | Both word passes use the original candidate planner and certificate. Neither needs a measurement adapter. |
| [Interactions](../../../../wiki/drafts/designs/optimization_interactions.md) and [predicate lifetimes](../../../../wiki/drafts/designs/predicate_lifetimes.md) | Factorial comparisons and detached predicate snapshots remain test-only. The hand-edited branch example lacks a general checked control-flow rewrite. |
| [Allocation structure](../../../../wiki/drafts/designs/allocation_structure.md), [production exchanges](../../../../wiki/drafts/designs/allocation_production.md) including `2dcc5a334948`, [spill scheduling](../../../../wiki/drafts/designs/spill_scheduling.md) | Group exchanges, saved-register cleanup, callee information, reload-aware pricing and direct-transfer scratch handling already run implicitly. The reference solver and inverse research switches isolate measurements. |
| [Recovery trace](../../../../wiki/drafts/designs/recovery_trace.md) at `cb1e8cf07e76` and [frontier](../../../../wiki/drafts/designs/recovery_frontier.md) at `2229c7b9db63` | The production choices compare completed alternatives. Forced victim lists, wide tracing and prediction without an ordinary price remain research controls. Simultaneous coverage is a new bounded extension. |

The installed Rust compiler consumes the authored Build names. The Omega
catalog, Build counters, phase projections and corresponding extraction,
placement, pressure and recovery packages consume the same selections.
The Omega stage orchestration currently validates envelopes. Package tests
exercise these algorithms directly and do not establish an end-to-end
self-hosted compiler run.

## Reproduce the checks

Run from the repository root with the shipped compiler. The graph example
includes a package dependency. The tests trap on an unexpected value.

```text
omega build --validator TargetOperationCorrespondence --validator FixedFrameCorrespondence source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/graph_search/positive/shared_words/build.omg
omega build --compare-tests source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/graph_search/positive/shared_words/build.omg
omega build --compare-tests --disable-optimization SelectedPressureAwareScheduling source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/pressure_order/positive/delayed/build.omg
omega build --compare-tests --disable-optimization AdvancedSpillRecovery --disable-optimization RematerializationAlternatives source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/tests/fixtures/allocation_recovery/positive/masked_cut_9/build.omg
omega build source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/graph_search/negative/duplicate/build.omg
```

The last command must refuse duplicate `SelectedRegionLookback` before
publication. Repeat the other commands with one `--disable-optimization`
per unwanted name. Check requested, applied and effective names in the
rollback receipt. A name in the optimizer report records selection. It
does not promise that every function changed.

On Windows x86-64, the delayed XOR case interleaved XORs with calls only
after both passes ran. The masked search changed code under either
single-shortage route. Simultaneous coverage alone changed the Linux
x86-64 image and left the Windows x86-64 image unchanged. Region lookback
exchanged the multiply operands of an Arm64 multiply-add. The graph
fixture need not exhaust the ordinary budget. The extractor test
`sizes_tables_from_surviving_choices_and_keeps_fallback_separate` checks
the row-limit fallback and the extended certificate against the same
minimum. The placement test
`a_repair_can_share_its_new_producer_with_an_earlier_consumer` compares
one pass and revisiting on the identical graph.
