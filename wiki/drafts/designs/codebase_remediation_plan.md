# Codebase Remediation & Architecture Plan

**Purpose:** Coordinate five parallel architectural tracks that fix the largest
measured blowups across `source-rust/` and `source/` (baseline measured at
`957a862ee33d2` on 2026-12-07). The owner authorized both the phased plan and
rewriting `source-rust/`'s cloned AST crates onto additive side-tables on
2026-12-07.

**Deletion condition:** Delete this draft once all five pillars meet their exit
criteria and their remaining checks live in `tools/ratchets/`,
`wiki/benchmarks/`, and [rust_compiler_completion.md](../reference/rust_compiler_completion.md).

---

## Architecture Overview

```mermaid
flowchart LR
    subgraph P1["Pillar 1: Frontend"]
        A1["Demand-driven Psi 04 (no unused lib copies)"]
        A2["Additive side-table Ast + drain Stage 05 read/"]
    end
    subgraph P2["Pillar 2: Semantics & Proofs"]
        B1["Single PlaceKey / Overlap (place_transport: 48 -> 0)"]
        B2["Compact proof combinators (retire 12k-line builders)"]
    end
    subgraph P3["Pillar 3: Native Backend"]
        C1["Linear-time spill recovery (scale_joins <= 4.5x)"]
        C2["Hot-loop & SIMD codegen (Squalr 2-12% -> >=50% Rust)"]
    end
    subgraph P4["Pillar 4: Self-Hosted source/"]
        D1["Split 20k+ .omg monoliths into NN_x-to-y stages"]
        D2["Unified ARM64/x86-64 regalloc + 4 self-host benchmarks"]
    end
    subgraph P5["Pillar 5: Hygiene & Matrix"]
        E1["Ratchets -> 0 (cache_state, dangling IDs)"]
        E2["6-host qualification + fix Windows mbx deadlock"]
    end

    P1 --> P2 --> P3 --> P4 --> P5
```

---

## Measured Baseline (2026-12-07)

- **Rust compiler (`source-rust/`):** 2,331,846 lines across 6,111 `.rs` files
  and 209 Cargo crates (1,768,328 production / 563,518 test; 54 production files
  >= 2,000 lines). Release binary: 171.2 MB (`macos_arm64`), 155.2 MB
  (`windows_x86_64`). Clean release build: 5m 30s on i9-12900K.
- **Omega compiler & library (`source/`):** 278,494 lines across 1,668 `.omg`
  files. Largest files (`lower.omg` 23.5k, `check.omg` 20.8k) are 2x larger than
  the largest Rust file.

---

## Pillar 1: Frontend (`Psi 04` Floor + Stage 05 `read/` + Additive Side-Table `Ast`)

### Measured Problem
- **High compile floor:** Trivial `floor` takes 693–1,082 ms and 349–364 MiB RSS,
  with `Psi 04` consuming 31–36% of wall time
  ([macos_arm64.md](../../benchmarks/macos_arm64.md),
  [windows_x86_64.md](../../benchmarks/windows_x86_64.md)). `filesystem` takes
  5.2–8.5 s and 1.1–1.2 GiB RSS.
- **Stage 05 `read/` contract leak:**
  [05_prepared-typed-trees-to-lowered-program/src/read/](../../../source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/read)
  is 151,799 lines (170 files) with 476 `Unserved::`/`unavailable(` matches
  because typing does not publish resolved call, clause, and access facts.
- **Cloned AST tax:** `syntax-trees` (10.6k), `symbol-resolved-trees` (25.9k),
  and `typed-trees` (108.4k) total 144.9k lines of duplicated trees and
  copy-walkers ([compiler_pipeline_architecture.md](compiler_pipeline_architecture.md)).

### Plan
1. Make `Psi 04` demand-driven: stop deep-copying/specializing unused bundled
   library trees outside the validation subject's closure.
2. Execute the owner-authorized additive side-table `Ast` migration in
   `source-rust/` alongside `source/`: publish resolved call, clause, coercion,
   and access facts from stages `03`/`04` onto dense side-tables so Stage 05
   `read/` stops re-deriving them.
3. Drain the 476 `Unserved::`/`unavailable(` sites in Stage 05 `read/` and close
   the entry in [OWNER_CODE_CONCERNS.md](../../../OWNER_CODE_CONCERNS.md).

### Exit Criteria
- `floor` compile time < 200 ms and Peak RSS < 120 MiB.
- `filesystem` Peak RSS < 500 MiB.
- Stage 05 `read/` unaudited `Unserved::`/`unavailable(` count reaches 0.

---

## Pillar 2: Place Transport Unification & `psi/semantics` Proof Compaction

### Measured Problem
- [place_transport.txt](../../../tools/ratchets/place_transport.txt) ratchets 48
  files defining duplicate `*Place*`, `*Path*`, `*Projection*`, `*overlap*`, and
  `*rebase*` types/functions.
- [psi/semantics](../../../source-rust/subsystems/compiler/psi/semantics) is
  368,951 lines; the six largest production `.rs` files in the repo are
  hand-unrolled Rust proof-term builders (`binary.rs` 11,983, `bounds.rs`
  11,591, `ieee_arith.rs` 9,191, `bitwise.rs` 8,884, `div.rs` 6,897,
  `equality.rs` 5,876).

### Plan
1. Consolidate all 48 `place_transport.txt` sites onto one canonical `PlaceKey`,
   `Overlap`, and `Rebase`.
2. Replace hand-unrolled proof builders in `psi/semantics/proofs/` with compact
   composable proof combinators (and, longer term, pre-checked theory packages)
   split by mathematical theory (< 2,500 lines/file).

### Exit Criteria
- `tools/ratchets/place_transport.txt` drops from 48 to 0.
- No production file in `psi/semantics/` exceeds 2,500 lines.

---

## Pillar 3: Linear-Time Spill Recovery & Squalr Hot-Loop Codegen

### Measured Problem
- **Superlinear `Native 07: allocate`:** On `scale_joins` (4 -> 16 -> 64 live
  locals), register allocation blows up once GPRs spill:
  `1.0 -> 23.7 -> 209.3 ms` (**22.7x** then **8.8x**) on `windows_x86_64`, and
  `1.5 -> 15.1 ms` (**9.7x**) on `macos_arm64`.
- **Squalr codegen cliff (2.0%–12.2% of Rust on `windows_x86_64`):**
  Vector `u32` scan runs at 2.3% of Rust (264.5 vs 11,360.2 MiB/s), linear
  pointer scan at 2.0%, binary pointer scan at 3.8%, Boyer-Moore at 6.6%.
- **Backend churn:** `psi-to-code/pipeline` leads git churn (1,834 file
  touches in 500 commits).

### Plan
1. Profile `scale_joins_16x` in
   [03_selected-instructions-to-bound-framed-machine](../../../source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine)
   and eliminate quadratic spill-recovery / reanalysis loops.
2. Profile emitted x86-64/ARM64 assembly on Squalr's hottest loops and fix the
   limiting bottlenecks (SIMD vector lowering, bounds-check elimination from
   proved facts, loop-invariant hoisting, inner-helper inlining) inside the
   `X -> X` optimization stage
   [02_selected-instructions-to-selected-instructions](../../../source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions).

### Exit Criteria
- `scale_joins` (`1x -> 4x -> 16x`) shows 0 superlinear flags (<= 4.5x per 4x
  step) on both `windows_x86_64` and `macos_arm64`.
- Squalr native throughput reaches >= 50% of Rust on scalar/pointer scans and
  >= 40% on vector scans (all 6/6 bit-exact).

---

## Pillar 4: Split `source/` Monoliths & Benchmark Self-Hosting

### Measured Problem
- Single-file monoliths in `source/`: `lower.omg` (23,479 lines), `check.omg`
  (20,814), `index.omg` (11,375), `live_runner.omg` (8,469),
  `project_loader.omg` (8,445), `standalone.omg` (6,911), `emit.omg` (6,881),
  `psi_wire.omg` (6,753).
- All 4 self-hosted benchmark profiles (`Omega in [Omega in Rust]`, etc.) are
  unmeasured.

### Plan
1. Wire `--stats`, unify `check_body`/`optimize_body`, and unify ARM64/x86-64
   register allocation (`regalloc.omg`) per
   [compiler_pipeline_architecture.md](compiler_pipeline_architecture.md).
2. Split the 8 monoliths into `check-boundary`-enforced stage modules (< 3,000
   lines/file) while keeping self-hosting tests green on every PR.
3. Publish baseline scorecards for the self-hosted benchmark profiles.

### Exit Criteria
- No `.omg` file in `source/` exceeds 3,000 lines.
- `./target/release/xtask check-boundary` enforces the `NN_x-to-y` / `NN_x-to-x` DAG on
  `source/`.
- `Omega in [Omega in Rust]` and `Omega in [Omega in [Omega in Rust]]`
  scorecards are published with verified differential agreement.

---

## Pillar 5: Ratchets, Tooling, and Six-Host Qualification

### Measured Problem
- Open ratchets in [tools/ratchets/](../../../tools/ratchets):
  `dangling_task_ids.txt` (87), `cache_state.txt` (15),
  `contract_status_phrases.txt` (8).
- Pending host scorecards and qualification runs on `linux_arm64`,
  `macos_x86_64`, and `windows_arm64`
  ([rust_compiler_completion.md](../reference/rust_compiler_completion.md#pending-host-qualification-runs)).
- Local Windows `mbx` deadlock noted in
  [windows_x86_64.md](../../benchmarks/windows_x86_64.md).

### Plan
1. Burn down `dangling_task_ids.txt`, `cache_state.txt`, and
   `contract_status_phrases.txt` to 0.
2. Fix the Windows `mbx` deadlock.
3. Complete and record the remaining 3 host scorecards and qualification runs.
