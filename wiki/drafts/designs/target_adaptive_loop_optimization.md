# Target-Adaptive Loop Optimization and Automatic SIMD Widening

This design specifies target-adaptive loop optimization and automatic 128-bit to 256-bit SIMD widening in `psi-to-code`. It converges a two-round architectural review against `CathedralOS/Omega` into a seven-PR delivery plan.

## Core Principle

**The programmer owns the algorithm, data layout, and clean 1x (or 128-bit) semantic loop. The compiler owns:**

1. **Physical vector width** (`128b` vs `256b` AVX2),
2. **Independent iterations in flight** (`1x / 2x / 4x / 8x` interleaving), and
3. **Register-file and frontend capacity** (`16` GPR/YMM on Zen 4 vs `31` GPR / `32` NEON on Apple M4).

From **one** clean portable 128-bit `.omg` loop, `psi-to-code` can legally and deterministically produce:

| Target | Physical Implementation | Logical Iterations / Backedge |
|---|---|---:|
| Apple M4 (NEON) | `4 x Q` interleaved + `LDP`/`STP` | 4 |
| AMD Zen 4 (AVX2) | `1 x YMM` (contiguous or 2-row paired) | 2 |
| AMD Zen 4 (AVX2) | `2 x YMM` interleaved | 4 |
| AMD Zen 4 (high pressure) | `1 x XMM` (zero spills) | 1 |

---

## 1. Pipeline Placement and Unification

Introduce `SelectedLoopOptimization` (plus opt-in `SelectedLoopVersioning`) in `source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/selected_rewrites/loop_optimization/` right after `AeGraph` extraction and reduction reassociation, with a lightweight candidate-local simplifier (shared stride/base folding, duplicate broadcasts, load/ALU fusion) on the widened body:

```text
Instruction selection
  Baseline SIMD / address normalization
  Scalar cleanup & acyclic call inlining
  Packed vector promotion
  AeGraph extraction
  Reduction reassociation
  -> SelectedLoopOptimization (discovery -> dependence -> width/interleave DP -> local simplify)
  Pressure-aware scheduling
  -> Path-sensitive AVX boundary finalization (vzeroupper)
  Verify selected-plan invariants
  Liveness & allocation legality
Register allocation (02_allocate; optional bounded driver-level Tier-3 comparison)
Frame planning -> Encoding & layout (03_emit)
```

| Existing Component | Fate |
|---|---|
| `selected-instructions/analyses/src/auto_vectorize/unroll.rs` | Generalize `Demand`/`Layout` into shared loop-cost analysis |
| `selected-instructions/analyses/src/simd_cost.rs` & `profiles.rs` | Single cost authority (extend with lane insert/extract, shuffle ports, frontend limits; decouple deployment ISA from tuning CPU) |
| `selected-instructions/analyses/src/auto_vectorize/disjointness.rs` | Extract `proves_stage03_disjointness` into shared dependence analysis |
| `vector_promotion/control_flow/loop_unroll.rs` | Keep as full-expansion candidate for tiny constant loops (`2..=8`), coordinated with the planner |
| AArch64 loop unrolling | Choose the unroll factor before register allocation. The encoder does not duplicate loop bodies. |

---

## 2. Central Abstraction: Independent 128-bit Lane Pairing

**Separate memory topology from computation topology.**

For any 128-bit operation `F`, a 256-bit AVX2 replacement `G` is legal whenever:

```text
G(concat(a0, a1), concat(b0, b1)) = concat(F(a0, b0), F(a1, b1))
```

```rust
enum PairAccess {
    Contiguous32,                                   // 1D: single vmovdqu ymm
    Independent16 { second_offset: AffineOffset },  // 2D strided rows: vmovdqu xmm + vinserti128
    Shared16,                                       // broadcast / invariant across both iterations
}

enum PairComputation {
    Elementwise,
    Independent128Lanes,   // vpunpck*, vpackuswb, vpmaddwd, vpmulhrsw, vpshufb, vphaddw
    WidenWithin128Lanes,   // u8x16 -> 2x i16x16 via WidenLowInLanes / WidenHighInLanes
}
```

Why this covers real media and DSP kernels cleanly:
- Omega's `packed_int256.rs` already defines `ConcatPair*`, `WidenLowInLanes*`, `WidenHighInLanes*`, `NarrowPairInLanes*`, `MulAddWordsI16x16ToI32x8`, `MulHighRoundScaleI16x16`, and `ShuffleBytesU8x32`.
- Packing row `r` in the low 128 bits and row `r+1` in the high 128 bits (`vinserti128` / `vextracti128`) lets every in-lane AVX2 instruction execute on two strided rows simultaneously with zero cross-lane fixups — directly covering H.264 6-tap FIR MC, HEVC DCT/SAO, AV1 CDEF, and Opus CELT.

---

## 3. Fact Preservation (No Stage-Contract Leaks)

Audit of `00_admit -> 01_select` confirmed that Omega already preserves structural ownership all the way to `SelectedFunctionContracts.structural`, `SelectedMemoryAccess`, and `proves_stage03_disjointness(...)`.

Three narrow stage-contract gaps are closed at their producing owners:

1. **Block-entry claims:** Carry `block_entry_claims` into `SelectedFunctionContracts` (in addition to function-entry claims).
2. **Backing-storage provenance:** Add `AccessFootprint { root: StorageRootId, storage_version, displacement: AffineByteOffset, width, access }` for derived subviews and pointer-inducted strided loops.
3. **Runtime ISA feature availability (`|x86|::cpu_supports`):** Add a forward must-analysis `FeatureAvailability` over `SelectedInstructionKind::RegisterAccess(CpuFeatureProbe)` (which lowers from Terminal Psi `OperationKind::CpuSupports`), honoring `Guaranteed` / `Runtime` / `Disabled` build policies.
   - Loops dominated by an existing `cpu_supports(Avx2)` guard get zero dispatch overhead.
   - Unguarded loops in baseline x86-64 binaries can optionally use `SelectedLoopVersioning` (hoisting the probe to the outer loop or process-cached feature bit, gated by a break-even trip-count threshold, with path-sensitive `vzeroupper`).

**Alias resolution priority:** existing Stage 03 proof -> affine footprint disjointness -> (opt-in) runtime overlap check -> ordered baseline. Never reconstruct ownership from raw machine addresses.

---

## 4. Joint Cost Model and 3-Tier Register-Allocation Fidelity

Use bounded enumeration over `LoopShape { iterations_per_vector: 1|2, interleave: 1|2|4|8, accumulators, paired_transfers }` scored in Omega's integer quarter-cycle model:

- `throughput = max(load, store, alu, shuffle, agu, frontend_issue)`
- `recurrence_bound = ceil(U / A) * L` (only split accumulators `A > 1` for certified associative reductions; preserve strict IEEE-754 float order by default)
- `group_cycles = max(throughput, recurrence_bound) + spill_cost + frontend_penalty`
- Deterministic tie-break: `total_cycles -> spill_cost -> encoded_bytes -> smaller expansion -> stable ordinal` (with >=5% minimum predicted gain).

To guarantee zero unexpected steady-state spill regressions (especially on Zen 4's 16 registers + Win64 nonvolatile `XMM6-XMM15`):

1. **Tier 1 (Cheap pruning):** Scheduled last-use peak live count (GPR + Vec banks, live-throughs, tied operands).
2. **Tier 2 (Constraint-aware feasibility):** Reuse `02_allocate`'s `FunctionAllocationLegality` / `CandidateViews` / `ValidatedRegisterReservationProfile` on the top 2 candidates (XMM/YMM bank aliasing, 2-address legacy SSE vs 3-operand VEX, Win64 callee-save cost, early clobbers, backedge copies).
3. **Tier 3 (Driver-level allocation trial):** For borderline high-value functions, run a bounded whole-function `02_allocate` comparison at the driver boundary (no reverse dependency from `01_select -> 02_allocate`) and pick the winner on actual spills, reloads, and copies.

---

## 5. Phased 7-PR Implementation Roadmap

| PR | Deliverable | Exit Gate |
|---|---|---|
| **1** | Shared loop analysis, dry-run decision diagnostics, extract `proves_stage03_disjointness` | Diagnostic report explains exactly why representative codec loops qualify or fail |
| **2** | `FeatureAvailability` must-analysis + `block_entry_claims` & `AccessFootprint` provenance | Existing guarded AVX2 regions recognized; disabled features & unresolved aliases fail closed |
| **3** | 128->256 contiguous pairing (`Contiguous32`) + explicit lane-equivalence catalog | Portable 128b `.omg` emits YMM on AVX2, stays narrow without, exact Psi/native parity on odd counts |
| **4** | 2D strided row pairing (`Independent16`), `InLanes` widening/packing/shuffle support | Real FIR, transform, and clipping kernels emit paired-row AVX2 |
| **5** | Joint width/interleave selector, candidate-local simplifier, Tier 1-3 allocation fidelity | Predicted vs actual pressure, spills, and cycles measured on Zen 4 & M4 |
| **6** | Automatic hosted `SelectedLoopVersioning` + path-sensitive `vzeroupper` verification | Single baseline x86-64 binary runs cleanly with and without AVX2 |
| **7** | General scalar counted loops, certified reductions, retire late AArch64 unrolling | Parity across all existing M4 + Zen 4 kernels with legacy byte-level unroller removed |

### Built-in Decision Diagnostic (from PR 1)

```text
loop #17
  iterations       runtime
  feature          AVX2, established by block #4
  independence     exclusive dst, distinct src
  topology         independent 128-bit rows

  candidate       GPR  VEC  spills  cycles/row
  128 x 1          7    9      0       13.50
  128 x 2          8   15      1       12.25
  256 x 1          8   10      0        8.75
  256 x 2         10   17      3       15.00

  selected         256 x 1
```
