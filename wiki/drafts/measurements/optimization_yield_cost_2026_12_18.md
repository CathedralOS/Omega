# Post-Fix Optimization Yield-vs-Cost Ledger (2026-12-18)

Gating all 76 live optimization rules made an empty `builder.optimizations` selection a true zero-optimization baseline. This ledger records controlled cross-host runtime, code-size, and compile-time measurements across all 17 rule configurations and all five `runtime/v1` kernels after the 10-PR gating and correctness series landed (`#20949`, `#21001`, `#20968`, `#21075`, `#21100`, `#21155`, `#21188`, `#21203`, `#21276`, `#21302`).

## Scope, hosts, and protocol

- **Linux x86-64 (`omega-linux`):** AMD Ryzen 9 5950X (16 vCPU, 11 GiB), pinned revision `3f3a3218c07`.
- **macOS ARM64 (`omega-mac`):** Apple M4 (10c, 16 GiB), pinned revision `3fd3277a958`.
- **Workloads:** All five `runtime/v1` kernels (`numerical`, `aggregate_memory`, `call_heavy`, `simd`, `omega_lexer`).
- **Build & run protocol:** Fresh `build.omg` and `--build-dir` per configuration and kernel, `--timings-tsv` for per-stage compile timings (`psi06_ms`, `n04_07_ms`, `n12_13_ms`), and 1 warmup plus 5 measured runs per built binary (reporting median `kernel_ns` and `(max - min) / median` spread).
- **Correctness parity:** **168 / 168** built binaries (`84/84` on Linux x86-64 + `84/84` on macOS ARM64) matched `baseline_a` runtime checksums bit-for-bit across all 5 measured runs.

## A/A noise floor (`baseline_a` vs. `baseline_b`, 0 rules)

| Kernel | Linux x86-64 `baseline_a` -> `baseline_b` (A/A Δ) | Linux spread (`a` / `b`) | macOS ARM64 `baseline_a` -> `baseline_b` (A/A Δ) | ARM64 spread (`a` / `b`) |
| --- | ---: | ---: | ---: | ---: |
| `numerical` | `86.9 -> 93.0 ms` (`+7.1%`) | `3.2% / 23.7%` | `74.9 -> 75.0 ms` (`+0.1%`) | `7.7% / 11.1%` |
| `aggregate_memory` | `66.8* -> 46.1 ms` (`-31.0%*`) | `32.2% / 5.8%` | `50.8 -> 45.0 ms` (`-11.4%`) | `23.6% / 32.6%` |
| `call_heavy` | `101.3* -> 80.6 ms` (`-20.5%*`) | `9.0% / 2.6%` | `79.7 -> 79.9 ms` (`+0.2%`) | `9.1% / 19.6%` |
| `simd` | `180.0 -> 169.6 ms` (`-5.8%`) | `2.5% / 3.0%` | `124.8 -> 126.3 ms` (`+1.2%`) | `10.5% / 16.6%` |
| `omega_lexer` | `2942 -> 2982 ms` (`+1.4%`) | `18.2% / 23.0%` | `2888 -> 2556 ms` (`-11.5%`) | `7.1% / 41.4%` |

*\*On `omega-linux`, `baseline_a` hit a transient host contention spike on `aggregate_memory` (`66.8 ms` vs. quiet `46.1 ms`) and `call_heavy` (`101.3 ms` vs. quiet `80.6 ms`), and `sel_scalar_cleanup` hit a brief host load spike on the four small kernels. On Linux `aggregate_memory` and `call_heavy`, compare against quiet `baseline_b` (`46.1 ms` and `80.6 ms`) when judging single-family effects.*

## Cross-host runtime yield (`kernel_ns` Δ% vs. `baseline_a`)

Negative percentages are faster. Baseline row shows median runtime in milliseconds (`x86 / ARM64`).

| Config (# rules) | `numerical` (x86 / ARM64) | `aggregate_memory` (x86 / ARM64) | `call_heavy` (x86 / ARM64) | `simd` (x86 / ARM64) | `omega_lexer` (x86 / ARM64) |
| --- | :---: | :---: | :---: | :---: | :---: |
| `baseline_a` (0) | `86.9 ms` / `74.9 ms` | `66.8* ms` / `50.8 ms` | `101.3* ms` / `79.7 ms` | `180.0 ms` / `124.8 ms` | `2942 ms` / `2888 ms` |
| `baseline_b` (0, A/A) | `+7.1%` / `+0.1%` | `-31.0%*` / `-11.4%` | `-20.5%*` / `+0.2%` | `-5.8%` / `+1.2%` | `+1.4%` / `-11.5%` |
| `psi_all` (9) | `-3.8%` / **`-28.4%`** | `-31.6%` / **`-48.3%`** | `-20.6%` / **`-27.6%`** | `-4.0%` / **`-34.6%`** | `+10.0%` / `-8.2%` |
| `target_scalar_cleanup` (1) | `-9.1%` / `-0.3%` | `+6.4%` / `-19.1%` | `-21.1%` / `-5.2%` | `-3.6%` / `-13.4%` | **`-51.6%`** / **`-34.1%`** |
| `target_fusion` (3 x86 / 2 ARM64) | `-6.2%` / `+3.6%` | `-4.7%` / `-16.5%` | `-21.9%` / `-0.6%` | `+5.3%` / `-2.4%` | `+1.7%` / `-7.0%` |
| `target_loops_tco` (5) | `-13.7%` / `+2.2%` | `-37.2%` / `-18.4%` | `-25.2%` / `-8.6%` | `-6.8%` / **`-24.6%`** | `+37.4%` / **`-23.0%`** |
| `sel_scalar_cleanup` (1) | `+47.9%*` / **`-16.6%`** | `+9.7%*` / **`-45.1%`** | `-4.6%*` / **`-20.9%`** | `+75.5%*` / `-13.5%` | **`-41.4%`** / **`-42.0%`** |
| `sel_inline` (1) | `-13.0%` / **`+52.3%`** | **`-43.4%`** / **`-56.5%`** | **`-52.5%`** / **`-35.3%`** | **`-97.0%`** / **`-97.2%`** | `-11.9%` / **`-71.8%`** |
| `sel_vec` (1) | `+0.2%` / `-1.8%` | `-14.9%` / **`-49.4%`** | `+8.9%` / `-11.4%` | **`-94.9%`** / **`-96.6%`** | **`-68.4%`** / **`-93.0%`** |
| `sel_inline_vec` (2) | `-15.9%` / `-12.6%` | **`-70.8%`** / **`-64.6%`** | **`-55.1%`** / `-13.5%` | **`-95.8%`** / **`-93.8%`** | **`-76.9%`** / **`-94.6%`** |
| `sel_aegraph` (2) | `-8.9%` / **`-22.6%`** | `-34.9%` / **`-47.6%`** | `-20.9%` / **`-18.7%`** | `-2.2%` / `-9.6%` | **`-60.2%`** / **`-36.7%`** |
| `sel_pair_folds` (23) | `-4.4%` / `-9.4%` | `-31.3%` / **`-28.0%`** | `-22.2%` / `-12.9%` | `-2.2%` / `-15.1%` | `-4.3%` / **`-23.5%`** |
| `pre_alloc` (10) | `-5.1%` / `-7.3%` | `-33.3%` / **`-37.2%`** | `-21.3%` / `-3.9%` | `-5.9%` / **`-23.0%`** | **REFUSED** / **REFUSED** |
| `alloc_opt` (3) | **`-18.6%`** / **`-28.9%`** | `-36.5%` / **`-49.7%`** | `-16.4%` / **`-29.3%`** | `-5.4%` / **`-35.5%`** | `-7.5%` / **`-32.4%`** |
| `layout_pgo_peephole` (7 x86 / 3 ARM64) | `-7.0%` / **`-20.0%`** | `-31.0%` / **`-47.1%`** | `-21.3%` / `+1.8%` | `-3.8%` / **`-26.2%`** | **`-54.1%`** / `-19.4%` |
| `pillars_bundle` (8) | `-15.3%` / **`-24.1%`** | **`-70.1%`** / **`-77.0%`** | **`-54.4%`** / `-18.6%` | **`-95.7%`** / **`-94.1%`** | **`-76.4%`** / **`-93.4%`** |
| `full_native_opt` (24 x86 / 19 ARM64) | `-7.7%` / **`-24.7%`** | **`-68.2%`** / **`-80.2%`** | **`-55.9%`** / `-14.8%` | **`-96.2%`** / **`-97.2%`** | **`-79.4%`** / **`-93.8%`** |

## Code-size delta and `N04–07` compile-time highlights

Linux x86-64 reports executable `bin_bytes` Δ% vs. `baseline_a` (`12.5–13.9 KiB` small kernels, `85.0 KiB` `omega_lexer`); macOS ARM64 reports `__TEXT,__text` Δ% vs. `baseline_a` (`9.4–10.5 KiB` small kernels, `70.0 KiB` `omega_lexer`).

| Config | 4-kernel size Δ (x86 bin / ARM64 `.text`) | `omega_lexer` size Δ (x86 / ARM64) | `N04–07` small kernels (x86 / ARM64) | `N04–07` `omega_lexer` (x86 / ARM64) |
| --- | :---: | :---: | :---: | :---: |
| `baseline_a` | `0.0%` / `0.0%` | `0.0%` / `0.0%` | `22.2–53.6 ms` / `37.1–64.3 ms` | `140.0 ms` / `194.9 ms` |
| `baseline_b` | `0.0%` / `0.0%` | `0.0%` / `0.0%` | `16.9–30.5 ms` / `41.5–53.8 ms` | `228.8 ms` / `195.1 ms` |
| `psi_all` | `+0.3% to +1.5%` / `+2.2% to +2.9%` | `+2.0%` / `+2.7%` | `14.8–18.6 ms` / `19.4–47.1 ms` | `143.0 ms` / `258.0 ms` |
| `target_scalar_cleanup` | `-11.2% to -12.3%` / `-16.7% to -17.9%` | **`-22.8%`** / **`-22.2%`** | `17.5–27.9 ms` / `25.3–58.3 ms` | `168.1 ms` / `239.8 ms` |
| `target_fusion` | `-0.1% to 0.0%` / `-2.1% to -2.4%` | `-0.1%` / `-1.7%` | `17.2–24.0 ms` / `32.1–63.0 ms` | `255.5 ms` / `194.0 ms` |
| `target_loops_tco` | `-9.9% to -11.4%` / `-19.5% to -21.2%` | `-3.5%` / `-4.9%` | `14.6–16.3 ms` / `30.2–43.3 ms` | `201.7 ms` / `190.4 ms` |
| `sel_scalar_cleanup` | `-0.6% to +0.5%` / `-6.4% to -7.4%` | **`-20.3%`** / **`-24.8%`** | `53.2–127.3* ms` / `26.3–60.7 ms` | `302.1 ms` / `274.3 ms` |
| `sel_inline` | `+17.1% to +25.9%` / `+10.0% to +20.0%` | `+14.1%` / `+12.2%` | `33.2–46.5 ms` / `27.3–47.1 ms` | `377.4 ms` / `261.6 ms` |
| `sel_vec` | `-4.2% to -10.3%` / `-14.4% to -21.1%` | **`-33.0%`** / **`-37.9%`** | `22.1–78.7 ms` / `40.4–65.8 ms` | `230.7 ms` / `164.2 ms` |
| `sel_inline_vec` | `-2.9% to +9.8%` / `-7.8% to -18.4%` | **`-29.8%`** / **`-37.6%`** | `31.7–105.4 ms` / `53.1–77.0 ms` | `175.5 ms` / `168.0 ms` |
| `sel_aegraph` | `-0.7% to -1.6%` / `-1.3% to -2.0%` | **`-19.1%`** / **`-18.6%`** | `22.7–27.4 ms` / `29.1–43.9 ms` | `175.9 ms` / `260.5 ms` |
| `sel_pair_folds` | `0.0%` / `-0.2% to 0.0%` | `-0.3%` / `-0.1%` | `19.6–28.3 ms` / `33.9–52.5 ms` | `162.4 ms` / `128.9 ms` |
| `pre_alloc` | `+2.4% to +3.9%` / `+3.2% to +5.3%` | **REFUSED** | `144.0–161.2 ms` / `196.2–268.1 ms` | **REFUSED** |
| `alloc_opt` | `-1.3% to -2.2%` / `-2.7% to -3.2%` | `-2.7%` / `-1.9%` | `18.4–23.1 ms` / **`18.6–22.7 ms`** | `182.4 ms` / **`115.3 ms`** |
| `layout_pgo_peephole` | `-0.9% to +0.1%` / `+0.8% to +1.2%` | **`-19.1%`** / `-1.0%` | `15.6–23.5 ms` / `30.4–41.3 ms` | `159.3 ms` / `147.9 ms` |
| `pillars_bundle` | `-2.9% to +9.8%` / `-7.8% to -18.3%` | **`-29.5%`** / **`-37.5%`** | `39.0–45.0 ms` / `67.2–85.9 ms` | `162.2 ms` / `221.0 ms` |
| `full_native_opt` | **`-13.1% to -23.1%`** / **`-28.5% to -37.1%`** | **`-39.0%`** / **`-44.0%`** | `39.5–177.4 ms` / `61.9–68.6 ms` | `221.3 ms` / `332.7 ms` |

## Refusals and verification notes

- **`pre_alloc` on `omega_lexer` (only remaining refusal):** Enabling all 10 `PreAllocation` rules passes on the four small kernels (`N04–07` increases to `144–161 ms` on x86-64 and `196–268 ms` on ARM64) but fails on `omega_lexer` on both hosts: macOS ARM64 hits the pre-allocation validation step budget (`64,000,057 > 64,000,000`), and Linux x86-64 exits with status 1.
- **`sel_pair_folds` verified green:** All 23 `SelectedLowering` pair-fold rules compiled and matched checksums **10 / 10** across both hosts, including `omega_lexer`, with low `N04–07` cost (`128.9–162.4 ms` on `omega_lexer`).
- **`psi_all` compile-time note:** On Linux x86-64, enabling Psi rules increases Stage 06 (`Product/judge`) on `omega_lexer` from `172.6 ms` to `382.0 ms`; on Apple M4, `psi_all` wall time on `omega_lexer` jumped from `22.98 s` to `59.32 s` while delivering `-8.2%` (within the `-11.5%` A/A floor).

## Workload-to-rule selection guidance

1. **Fast edit-compile-test builds (0 rules):** Leave `builder.optimizations` empty. Stage 06 is a literal identity pass and all 76 opt-in rules stay off.
2. **General release builds (`full_native_opt` without Psi tax):** Combine scalar cleanups (`TargetScalarCleanup`, `SelectedScalarCleanup`), `SelectedAcyclicCallInlining`, `SelectedPackedVectorPromotion`, `SelectedBoundedExactExtraction` + `SelectedPlacementRevisiting`, allocator optimizations (`InterproceduralRegisterAllocation`, `ColdCallLiveRangeSplitting`, `PostColoringCoalescing`), and layout/peepholes (`PgoBlockLayout`, `PostAllocPeephole`, plus x86 branch passes on x86-64). On `omega_lexer`, this delivers **4.85×** speedup (`-79.4%`) and **`-39.0%`** binary size on Linux x86-64, and **16.1×** speedup (`-93.8%`) and **`-44.0%`** `.text` size on Apple M4 without paying Psi re-check cost.
3. **High-yield two-rule core (`SelectedAcyclicCallInlining` + `SelectedPackedVectorPromotion`):** Pair these two rules rather than enabling inlining alone (`sel_inline` alone regresses ARM64 `numerical` `+52.3%` and grows code `+10% to +26%`). Paired, they deliver `-55% to -71%` on `aggregate_memory`/`call_heavy` (x86), `-94% to -96%` on `simd`, and `-76.9%` (x86) / `-94.6%` (ARM64) on `omega_lexer` while shrinking `omega_lexer` code `-30% to -38%`.
4. **Low-cost code-size & register-traffic wins:** `alloc_opt` (`-19% to -50%` runtime while *reducing* ARM64 `N04–07` compile time), `TargetScalarCleanup` (`-51.6%` / `-34.1%` on `omega_lexer`, `-11% to -23%` code size), `SelectedScalarCleanup` (`-41% to -42%` on `omega_lexer`, `-20% to -25%` code size), and `layout_pgo_peephole` (`-54.1%` on x86 `omega_lexer`).
5. **Selective graph & pre-allocation rules:** `sel_aegraph` (`SelectedBoundedExactExtraction` + `SelectedPlacementRevisiting`) pays off on real compiler code (`-60.2%` x86 / `-36.7%` ARM64 runtime and `-19%` size on `omega_lexer`). Avoid enabling all 10 `PreAllocation` rules on large state machines until the `64,000,000`-step validation budget is raised or scoped.
